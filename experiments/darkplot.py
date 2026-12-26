"""
darkplot.py — High-resolution dark-mode scientific plotting engine built on PIL + NumPy.

Renders crisp, publication-grade 2x-supersampled dark-mode figures (downsampled with
LANCZOS anti-aliasing) with DejaVu Sans / DejaVu Sans Mono typography, supporting:
  - Multi-panel grid layouts
  - Linear and log10 axes (auto-ticks, minor/major gridlines, scientific notation)
  - Lines, markers, shaded confidence bands, error bars, reference slope guides
  - 2D heatmaps / field maps with perceptually uniform colormaps (inferno, viridis, coolwarm)
  - Colorbars, legends, clean annotations, mathematical Unicode labels

Deterministic, zero matplotlib dependency, fast (<0.3s per figure).
"""

from __future__ import annotations

import math
import os
from dataclasses import dataclass, field
from typing import Callable, Iterable, List, Optional, Sequence, Tuple

import numpy as np
from PIL import Image, ImageDraw, ImageFont

# Dark-mode scientific palette (high contrast, colorblind-friendly Okabe-Ito / Tokyo-Night inspired)
BG_FIG = (13, 17, 23)        # #0d1117
BG_AX = (20, 26, 35)         # #141a23
GRID_MAJOR = (42, 52, 68)    # #2a3444
GRID_MINOR = (29, 36, 48)    # #1d2430
SPINE_COLOR = (88, 104, 128) # #586880
TEXT_MAIN = (232, 238, 246)  # #e8eef6
TEXT_MUTED = (154, 168, 188) # #9aa8bc
TITLE_ACCENT = (245, 248, 252)

PALETTE = {
    "cyan":    (56, 211, 245),   # #38d3f5
    "amber":   (255, 184, 77),   # #ffb84d
    "coral":   (255, 107, 129),  # #ff6b81
    "emerald": (72, 219, 152),   # #48db98
    "violet":  (177, 140, 255),  # #b18cff
    "blue":    (96, 165, 250),   # #60a5fa
    "gold":    (250, 224, 96),   # #fae060
    "pink":    (244, 114, 182),  # #f472b6
    "slate":   (148, 163, 184),  # #94a3b8
    "white":   (240, 244, 248),
}

COLOR_CYCLE = [
    PALETTE["cyan"],
    PALETTE["amber"],
    PALETTE["coral"],
    PALETTE["emerald"],
    PALETTE["violet"],
    PALETTE["blue"],
    PALETTE["gold"],
    PALETTE["pink"],
]

FONT_DIR = "/usr/share/fonts/truetype/dejavu"
FONT_SANS = os.path.join(FONT_DIR, "DejaVuSans.ttf")
FONT_SANS_BOLD = os.path.join(FONT_DIR, "DejaVuSans-Bold.ttf")
FONT_MONO = os.path.join(FONT_DIR, "DejaVuSansMono.ttf")


def _load_font(path: str, size: int) -> ImageFont.FreeTypeFont:
    try:
        return ImageFont.truetype(path, size=size)
    except Exception:
        return ImageFont.load_default()


# Perceptually uniform / scientific colormap LUTs (256 x 3 uint8)
def _make_lut(stops: List[Tuple[float, Tuple[int, int, int]]]) -> np.ndarray:
    xs = np.linspace(0.0, 1.0, 256)
    pos = np.array([s[0] for s in stops], dtype=float)
    rgb = np.array([s[1] for s in stops], dtype=float)
    out = np.zeros((256, 3), dtype=np.uint8)
    for c in range(3):
        out[:, c] = np.clip(np.interp(xs, pos, rgb[:, c]), 0, 255).astype(np.uint8)
    return out


CMAPS = {
    "inferno": _make_lut([
        (0.00, (10, 8, 22)),
        (0.20, (66, 16, 104)),
        (0.45, (147, 38, 103)),
        (0.68, (221, 81, 58)),
        (0.86, (252, 165, 10)),
        (1.00, (252, 255, 164)),
    ]),
    "viridis": _make_lut([
        (0.00, (32, 16, 64)),
        (0.25, (59, 82, 139)),
        (0.50, (33, 145, 140)),
        (0.75, (94, 201, 98)),
        (1.00, (253, 231, 37)),
    ]),
    "coolwarm": _make_lut([
        (0.00, (43, 96, 222)),
        (0.25, (86, 165, 240)),
        (0.50, (28, 34, 46)),
        (0.75, (242, 128, 86)),
        (1.00, (255, 58, 92)),
    ]),
    "plasma": _make_lut([
        (0.00, (13, 8, 135)),
        (0.25, (126, 3, 168)),
        (0.50, (204, 71, 120)),
        (0.75, (248, 149, 64)),
        (1.00, (240, 249, 33)),
    ]),
}


def _nice_ticks(vmin: float, vmax: float, target: int = 5, log: bool = False) -> List[float]:
    if not (math.isfinite(vmin) and math.isfinite(vmax)) or vmax <= vmin:
        return [vmin]
    if log:
        pmin = math.floor(math.log10(max(vmin, 1e-300)))
        pmax = math.ceil(math.log10(max(vmax, 1e-300)))
        span = pmax - pmin
        step = 1 if span <= 6 else max(1, int(math.ceil(span / 5)))
        ticks = [10.0 ** p for p in range(pmin, pmax + 1, step)
                 if vmin * 0.999 <= 10.0 ** p <= vmax * 1.001]
        if len(ticks) < 2:
            ticks = [10.0 ** p for p in range(pmin, pmax + 1)]
        return ticks
    span = vmax - vmin
    raw_step = span / max(target, 2)
    mag = 10.0 ** math.floor(math.log10(raw_step))
    norm = raw_step / mag
    if norm <= 1.5:
        step = 1.0 * mag
    elif norm <= 3.0:
        step = 2.0 * mag
    elif norm <= 7.0:
        step = 5.0 * mag
    else:
        step = 10.0 * mag
    start = math.ceil(vmin / step - 1e-9) * step
    ticks = []
    val = start
    while val <= vmax + 1e-9 * step:
        if abs(val) < 1e-12 * step:
            val = 0.0
        ticks.append(val)
        val += step
    return ticks


def _fmt_tick(val: float, log: bool = False) -> str:
    if log and val > 0:
        exp = math.log10(val)
        if abs(exp - round(exp)) < 1e-6:
            e = int(round(exp))
            if -2 <= e <= 3:
                return f"{val:g}"
            sup_map = str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹")
            return f"10{str(e).translate(sup_map)}"
        return f"{val:.2g}"
    if val == 0:
        return "0"
    av = abs(val)
    if av >= 1e4 or av < 1e-2:
        return f"{val:.1e}".replace("e-0", "e-").replace("e+0", "e+")
    if abs(val - round(val)) < 1e-6:
        return f"{int(round(val))}"
    return f"{val:.3g}"


def _draw_dashed_polyline(
    draw: ImageDraw.ImageDraw,
    pts: List[Tuple[float, float]],
    color: Tuple[int, int, int],
    width: int,
    dash: int = 14,
    gap: int = 10,
) -> None:
    if len(pts) < 2:
        return
    drawing = True
    rem = float(dash)
    for (x0, y0), (x1, y1) in zip(pts[:-1], pts[1:]):
        dx, dy = x1 - x0, y1 - y0
        seg_len = math.hypot(dx, dy)
        if seg_len < 1e-6:
            continue
        ux, uy = dx / seg_len, dy / seg_len
        pos = 0.0
        while pos < seg_len:
            step = min(rem, seg_len - pos)
            if drawing:
                ax, ay = x0 + ux * pos, y0 + uy * pos
                bx, by = x0 + ux * (pos + step), y0 + uy * (pos + step)
                draw.line([(ax, ay), (bx, by)], fill=color, width=width)
            pos += step
            rem -= step
            if rem <= 1e-6:
                drawing = not drawing
                rem = float(dash if drawing else gap)


def _draw_marker(
    draw: ImageDraw.ImageDraw,
    cx: float,
    cy: float,
    marker: str,
    r: float,
    color: Tuple[int, int, int],
    outline: Tuple[int, int, int] = BG_AX,
) -> None:
    if marker == "o":
        draw.ellipse((cx - r, cy - r, cx + r, cy + r), fill=color, outline=outline, width=2)
    elif marker == "s":
        draw.rectangle((cx - r, cy - r, cx + r, cy + r), fill=color, outline=outline, width=2)
    elif marker == "^":
        pts = [(cx, cy - r * 1.2), (cx - r * 1.1, cy + r * 0.9), (cx + r * 1.1, cy + r * 0.9)]
        draw.polygon(pts, fill=color, outline=outline)
    elif marker == "D":
        pts = [(cx, cy - r * 1.15), (cx + r * 1.15, cy), (cx, cy + r * 1.15), (cx - r * 1.15, cy)]
        draw.polygon(pts, fill=color, outline=outline)
    elif marker == "x":
        draw.line((cx - r, cy - r, cx + r, cy + r), fill=color, width=3)
        draw.line((cx - r, cy + r, cx + r, cy - r), fill=color, width=3)


@dataclass
class Series:
    x: np.ndarray
    y: np.ndarray
    color: Tuple[int, int, int]
    label: Optional[str] = None
    width: int = 4
    dashed: bool = False
    marker: Optional[str] = None
    marker_size: float = 7.0
    yerr: Optional[np.ndarray] = None
    line: bool = True


@dataclass
class Band:
    x: np.ndarray
    y_lo: np.ndarray
    y_hi: np.ndarray
    color: Tuple[int, int, int]
    alpha: int = 55


@dataclass
class TextNote:
    x_frac: float
    y_frac: float
    text: str
    color: Tuple[int, int, int] = TEXT_MAIN
    align: str = "left"
    bg: bool = True


class Axes:
    def __init__(
        self,
        title: str = "",
        xlabel: str = "",
        ylabel: str = "",
        xlog: bool = False,
        ylog: bool = False,
        xlim: Optional[Tuple[float, float]] = None,
        ylim: Optional[Tuple[float, float]] = None,
    ):
        self.title = title
        self.xlabel = xlabel
        self.ylabel = ylabel
        self.xlog = xlog
        self.ylog = ylog
        self.xlim = xlim
        self.ylim = ylim
        self.series: List[Series] = []
        self.bands: List[Band] = []
        self.notes: List[TextNote] = []
        self.hlines: List[Tuple[float, Tuple[int, int, int], bool, Optional[str]]] = []
        self.vlines: List[Tuple[float, Tuple[int, int, int], bool, Optional[str]]] = []
        self.heatmap_data: Optional[np.ndarray] = None
        self.heatmap_cmap: str = "inferno"
        self.heatmap_vmin: Optional[float] = None
        self.heatmap_vmax: Optional[float] = None
        self.heatmap_cbar_label: str = ""
        self.heatmap_extent: Optional[Tuple[float, float, float, float]] = None
        self.legend_loc: str = "upper right"
        self.show_legend: bool = True
        self._color_idx: int = 0

    def _next_color(self) -> Tuple[int, int, int]:
        c = COLOR_CYCLE[self._color_idx % len(COLOR_CYCLE)]
        self._color_idx += 1
        return c

    def _resolve_color(self, color: Optional[object]) -> Tuple[int, int, int]:
        if color is None:
            return self._next_color()
        if isinstance(color, str):
            return PALETTE.get(color, COLOR_CYCLE[0])
        if isinstance(color, (tuple, list)) and len(color) >= 3:
            return (int(color[0]), int(color[1]), int(color[2]))
        return COLOR_CYCLE[0]

    def plot(
        self,
        x: Sequence[float],
        y: Sequence[float],
        color: Optional[object] = None,
        label: Optional[str] = None,
        width: int = 4,
        dashed: bool = False,
        marker: Optional[str] = None,
        marker_size: float = 7.0,
        yerr: Optional[Sequence[float]] = None,
        line: bool = True,
    ) -> None:
        self.series.append(
            Series(
                x=np.asarray(x, dtype=float),
                y=np.asarray(y, dtype=float),
                color=self._resolve_color(color),
                label=label,
                width=width,
                dashed=dashed,
                marker=marker,
                marker_size=marker_size,
                yerr=None if yerr is None else np.asarray(yerr, dtype=float),
                line=line,
            )
        )

    def scatter(
        self,
        x: Sequence[float],
        y: Sequence[float],
        color: Optional[object] = None,
        label: Optional[str] = None,
        marker: str = "o",
        marker_size: float = 7.5,
    ) -> None:
        self.plot(x, y, color=color, label=label, marker=marker, marker_size=marker_size, line=False)

    def fill_between(
        self,
        x: Sequence[float],
        y_lo: Sequence[float],
        y_hi: Sequence[float],
        color: Optional[object] = None,
        alpha: int = 55,
    ) -> None:
        self.bands.append(
            Band(
                x=np.asarray(x, dtype=float),
                y_lo=np.asarray(y_lo, dtype=float),
                y_hi=np.asarray(y_hi, dtype=float),
                color=self._resolve_color(color),
                alpha=alpha,
            )
        )

    def axhline(self, y: float, color: object = "slate", dashed: bool = True, label: Optional[str] = None) -> None:
        self.hlines.append((float(y), self._resolve_color(color), dashed, label))

    def axvline(self, x: float, color: object = "slate", dashed: bool = True, label: Optional[str] = None) -> None:
        self.vlines.append((float(x), self._resolve_color(color), dashed, label))

    def note(
        self,
        x_frac: float,
        y_frac: float,
        text: str,
        color: object = "white",
        align: str = "left",
        bg: bool = True,
    ) -> None:
        self.notes.append(TextNote(x_frac, y_frac, text, self._resolve_color(color), align, bg))

    def imshow(
        self,
        data: np.ndarray,
        cmap: str = "inferno",
        vmin: Optional[float] = None,
        vmax: Optional[float] = None,
        cbar_label: str = "",
        extent: Optional[Tuple[float, float, float, float]] = None,
    ) -> None:
        self.heatmap_data = np.asarray(data, dtype=float)
        self.heatmap_cmap = cmap
        self.heatmap_vmin = vmin
        self.heatmap_vmax = vmax
        self.heatmap_cbar_label = cbar_label
        self.heatmap_extent = extent

    def _compute_bounds(self) -> Tuple[float, float, float, float]:
        if self.heatmap_data is not None and not self.series:
            ny, nx = self.heatmap_data.shape
            if self.heatmap_extent is not None:
                return self.heatmap_extent
            return (0.0, float(nx - 1), 0.0, float(ny - 1))

        xs_all, ys_all = [], []
        for s in self.series:
            mask = np.isfinite(s.x) & np.isfinite(s.y)
            if self.xlog:
                mask &= s.x > 0
            if self.ylog:
                mask &= s.y > 0
            if np.any(mask):
                xs_all.append(s.x[mask])
                ys_all.append(s.y[mask])
                if s.yerr is not None:
                    ys_all.append(s.y[mask] + s.yerr[mask])
                    lo = s.y[mask] - s.yerr[mask]
                    if self.ylog:
                        lo = np.maximum(lo, s.y[mask] * 0.1)
                    ys_all.append(lo)

        if self.xlim is not None:
            xmin, xmax = self.xlim
        elif xs_all:
            xa = np.concatenate(xs_all)
            xmin, xmax = float(np.min(xa)), float(np.max(xa))
            if self.xlog:
                lx0, lx1 = math.log10(xmin), math.log10(xmax)
                pad = max(0.08 * (lx1 - lx0), 0.08)
                xmin, xmax = 10.0 ** (lx0 - pad), 10.0 ** (lx1 + pad)
            else:
                pad = max(0.05 * (xmax - xmin), 1e-6)
                xmin, xmax = xmin - pad, xmax + pad
        else:
            xmin, xmax = (0.1, 10.0) if self.xlog else (0.0, 1.0)

        if self.ylim is not None:
            ymin, ymax = self.ylim
        elif ys_all:
            ya = np.concatenate(ys_all)
            ymin, ymax = float(np.min(ya)), float(np.max(ya))
            if self.ylog:
                ly0, ly1 = math.log10(ymin), math.log10(ymax)
                pad = max(0.10 * (ly1 - ly0), 0.12)
                ymin, ymax = 10.0 ** (ly0 - pad), 10.0 ** (ly1 + pad)
            else:
                pad = max(0.08 * (ymax - ymin), 1e-6)
                ymin, ymax = ymin - pad, ymax + pad
        else:
            ymin, ymax = (0.1, 10.0) if self.ylog else (0.0, 1.0)

        return xmin, xmax, ymin, ymax

    def render(self, img: Image.Image, box: Tuple[int, int, int, int]) -> None:
        # box is (left, top, right, bottom) in 2x supersampled pixel coordinates
        x0, y0, x1, y1 = box
        draw = ImageDraw.Draw(img, "RGBA")

        f_title = _load_font(FONT_SANS_BOLD, 30)
        f_label = _load_font(FONT_SANS, 25)
        f_tick = _load_font(FONT_MONO, 21)
        f_leg = _load_font(FONT_SANS, 21)
        f_note = _load_font(FONT_MONO, 20)

        # Margins inside subplot cell
        pad_l = 128
        pad_r = 160 if self.heatmap_data is not None else 36
        pad_t = 62
        pad_b = 92

        px0, py0 = x0 + pad_l, y0 + pad_t
        px1, py1 = x1 - pad_r, y1 - pad_b
        pw, ph = max(px1 - px0, 10), max(py1 - py0, 10)

        # Panel background
        draw.rectangle((px0, py0, px1, py1), fill=BG_AX)

        xmin, xmax, ymin, ymax = self._compute_bounds()

        def tx(val: float) -> float:
            if self.xlog:
                u = (math.log10(max(val, 1e-300)) - math.log10(xmin)) / max(math.log10(xmax) - math.log10(xmin), 1e-12)
            else:
                u = (val - xmin) / max(xmax - xmin, 1e-12)
            return px0 + u * pw

        def ty(val: float) -> float:
            if self.ylog:
                v = (math.log10(max(val, 1e-300)) - math.log10(ymin)) / max(math.log10(ymax) - math.log10(ymin), 1e-12)
            else:
                v = (val - ymin) / max(ymax - ymin, 1e-12)
            return py1 - v * ph

        # Optional heatmap layer
        if self.heatmap_data is not None:
            data = self.heatmap_data
            vmin = float(np.nanmin(data)) if self.heatmap_vmin is None else self.heatmap_vmin
            vmax = float(np.nanmax(data)) if self.heatmap_vmax is None else self.heatmap_vmax
            if vmax <= vmin:
                vmax = vmin + 1e-9
            norm = np.clip((data - vmin) / (vmax - vmin), 0.0, 1.0)
            idx = (norm * 255).astype(np.uint8)
            lut = CMAPS.get(self.heatmap_cmap, CMAPS["inferno"])
            rgb = lut[idx]
            # Flip vertically so row 0 is at bottom (y_min)
            rgb = np.flipud(rgb)
            hm = Image.fromarray(rgb, mode="RGB").resize((pw, ph), resample=Image.NEAREST if min(data.shape) <= 24 else Image.BILINEAR)
            img.paste(hm, (px0, py0))

            # Colorbar
            cb_x0, cb_x1 = px1 + 18, px1 + 42
            grad = np.linspace(255, 0, ph).astype(np.uint8)[:, None]
            cb_rgb = np.repeat(lut[grad], cb_x1 - cb_x0, axis=1)
            img.paste(Image.fromarray(cb_rgb, mode="RGB"), (cb_x0, py0))
            draw.rectangle((cb_x0, py0, cb_x1, py1), outline=SPINE_COLOR, width=2)
            for frac in (0.0, 0.5, 1.0):
                val = vmin + frac * (vmax - vmin)
                yy = py1 - frac * ph
                draw.line((cb_x1, yy, cb_x1 + 6, yy), fill=SPINE_COLOR, width=2)
                draw.text((cb_x1 + 10, yy - 11), _fmt_tick(val, False), fill=TEXT_MUTED, font=f_tick)
            if self.heatmap_cbar_label:
                draw.text((cb_x0 - 4, py0 - 30), self.heatmap_cbar_label, fill=TEXT_MUTED, font=f_tick)

        # Gridlines & ticks
        xticks = _nice_ticks(xmin, xmax, target=5, log=self.xlog)
        yticks = _nice_ticks(ymin, ymax, target=5, log=self.ylog)

        if self.heatmap_data is None:
            for xv in xticks:
                sx = tx(xv)
                if px0 <= sx <= px1:
                    draw.line((sx, py0, sx, py1), fill=GRID_MAJOR, width=2)
            for yv in yticks:
                sy = ty(yv)
                if py0 <= sy <= py1:
                    draw.line((px0, sy, px1, sy), fill=GRID_MAJOR, width=2)

        # Reference lines
        for yv, col, dashed, _ in self.hlines:
            sy = ty(yv)
            if py0 <= sy <= py1:
                if dashed:
                    _draw_dashed_polyline(draw, [(px0, sy), (px1, sy)], col, width=3)
                else:
                    draw.line((px0, sy, px1, sy), fill=col, width=3)
        for xv, col, dashed, _ in self.vlines:
            sx = tx(xv)
            if px0 <= sx <= px1:
                if dashed:
                    _draw_dashed_polyline(draw, [(sx, py0), (sx, py1)], col, width=3)
                else:
                    draw.line((sx, py0, sx, py1), fill=col, width=3)

        # Shaded bands (clipped roughly to plot area)
        for b in self.bands:
            pts_top, pts_bot = [], []
            for xv, ylo, yhi in zip(b.x, b.y_lo, b.y_hi):
                if not (math.isfinite(xv) and math.isfinite(ylo) and math.isfinite(yhi)):
                    continue
                if self.xlog and xv <= 0:
                    continue
                if self.ylog and (ylo <= 0 or yhi <= 0):
                    continue
                sx = min(max(tx(xv), px0), px1)
                pts_top.append((sx, min(max(ty(yhi), py0), py1)))
                pts_bot.append((sx, min(max(ty(ylo), py0), py1)))
            if len(pts_top) >= 2:
                poly = pts_top + list(reversed(pts_bot))
                draw.polygon(poly, fill=(b.color[0], b.color[1], b.color[2], b.alpha))

        # Clip layer for series lines/markers so nothing bleeds outside plot frame
        overlay = Image.new("RGBA", img.size, (0, 0, 0, 0))
        odraw = ImageDraw.Draw(overlay, "RGBA")
        for s in self.series:
            pts = []
            valid_idx = []
            for i, (xv, yv) in enumerate(zip(s.x, s.y)):
                if not (math.isfinite(xv) and math.isfinite(yv)):
                    continue
                if self.xlog and xv <= 0:
                    continue
                if self.ylog and yv <= 0:
                    continue
                pts.append((tx(xv), ty(yv)))
                valid_idx.append(i)
            if s.yerr is not None:
                for i, (sx, sy) in zip(valid_idx, pts):
                    err = float(s.yerr[i])
                    if not math.isfinite(err) or err <= 0:
                        continue
                    y_hi = s.y[i] + err
                    y_lo = max(s.y[i] - err, ymin * 0.5) if self.ylog else (s.y[i] - err)
                    sy_hi, sy_lo = ty(y_hi), ty(y_lo)
                    odraw.line((sx, sy_lo, sx, sy_hi), fill=s.color, width=3)
                    odraw.line((sx - 6, sy_hi, sx + 6, sy_hi), fill=s.color, width=3)
                    odraw.line((sx - 6, sy_lo, sx + 6, sy_lo), fill=s.color, width=3)
            if s.line and len(pts) >= 2:
                if s.dashed:
                    _draw_dashed_polyline(odraw, pts, s.color, width=s.width)
                else:
                    odraw.line(pts, fill=s.color, width=s.width, joint="curve")
            if s.marker:
                for sx, sy in pts:
                    _draw_marker(odraw, sx, sy, s.marker, s.marker_size, s.color)

        # Paste clipped series overlay inside plot box
        crop = overlay.crop((px0, py0, px1, py1))
        img.paste(crop, (px0, py0), crop)

        # Plot frame spine
        draw.rectangle((px0, py0, px1, py1), outline=SPINE_COLOR, width=3)

        # Axis ticks & tick labels
        for xv in xticks:
            sx = tx(xv)
            if px0 - 1 <= sx <= px1 + 1:
                draw.line((sx, py1, sx, py1 + 8), fill=SPINE_COLOR, width=2)
                lbl = _fmt_tick(xv, self.xlog)
                tw = draw.textlength(lbl, font=f_tick)
                draw.text((sx - tw / 2, py1 + 14), lbl, fill=TEXT_MUTED, font=f_tick)

        for yv in yticks:
            sy = ty(yv)
            if py0 - 1 <= sy <= py1 + 1:
                draw.line((px0 - 8, sy, px0, sy), fill=SPINE_COLOR, width=2)
                lbl = _fmt_tick(yv, self.ylog)
                tw = draw.textlength(lbl, font=f_tick)
                draw.text((px0 - 14 - tw, sy - 11), lbl, fill=TEXT_MUTED, font=f_tick)

        # Title
        if self.title:
            tw = draw.textlength(self.title, font=f_title)
            draw.text((px0 + (pw - tw) / 2, y0 + 16), self.title, fill=TITLE_ACCENT, font=f_title)

        # X-label
        if self.xlabel:
            tw = draw.textlength(self.xlabel, font=f_label)
            draw.text((px0 + (pw - tw) / 2, py1 + 48), self.xlabel, fill=TEXT_MAIN, font=f_label)

        # Y-label (rotated 90° CCW)
        if self.ylabel:
            txt_img = Image.new("RGBA", (ph + 80, 44), (0, 0, 0, 0))
            tdraw = ImageDraw.Draw(txt_img)
            tw = tdraw.textlength(self.ylabel, font=f_label)
            tdraw.text(((ph + 80 - tw) / 2, 6), self.ylabel, fill=TEXT_MAIN, font=f_label)
            rot = txt_img.rotate(90, expand=True)
            img.paste(rot, (x0 + 8, py0 - 40), rot)

        # Legend
        leg_items = [(s.label, s.color, s.dashed, s.marker, s.line) for s in self.series if s.label]
        for _, col, dashed, lbl in self.hlines:
            if lbl:
                leg_items.append((lbl, col, dashed, None, True))
        for _, col, dashed, lbl in self.vlines:
            if lbl:
                leg_items.append((lbl, col, dashed, None, True))

        if self.show_legend and leg_items:
            line_h = 30
            max_tw = max(draw.textlength(lbl, font=f_leg) for lbl, *_ in leg_items)
            box_w = int(max_tw) + 64
            box_h = len(leg_items) * line_h + 18
            margin = 16
            if "right" in self.legend_loc:
                lx0 = px1 - box_w - margin
            else:
                lx0 = px0 + margin
            if "lower" in self.legend_loc:
                ly0 = py1 - box_h - margin
            else:
                ly0 = py0 + margin
            draw.rounded_rectangle(
                (lx0, ly0, lx0 + box_w, ly0 + box_h),
                radius=10,
                fill=(13, 17, 23, 218),
                outline=(68, 82, 102, 220),
                width=2,
            )
            for idx, (lbl, col, dashed, marker, has_line) in enumerate(leg_items):
                cy = ly0 + 10 + idx * line_h + line_h // 2
                if has_line:
                    if dashed:
                        _draw_dashed_polyline(draw, [(lx0 + 14, cy), (lx0 + 46, cy)], col, width=4, dash=8, gap=6)
                    else:
                        draw.line((lx0 + 14, cy, lx0 + 46, cy), fill=col, width=4)
                if marker:
                    _draw_marker(draw, lx0 + 30, cy, marker, 6.0, col)
                draw.text((lx0 + 54, cy - 12), lbl, fill=TEXT_MAIN, font=f_leg)

        # Annotations / inset notes
        for note in self.notes:
            lines = note.text.split("\n")
            line_h = 26
            tw = max(draw.textlength(ln, font=f_note) for ln in lines)
            th = len(lines) * line_h
            nx = px0 + note.x_frac * pw
            ny = py0 + (1.0 - note.y_frac) * ph
            if note.align == "right":
                nx -= tw
            elif note.align == "center":
                nx -= tw / 2
            if note.bg:
                draw.rounded_rectangle(
                    (nx - 10, ny - 8, nx + tw + 10, ny + th + 6),
                    radius=8,
                    fill=(13, 17, 23, 220),
                    outline=(72, 88, 110, 210),
                    width=2,
                )
            for i, ln in enumerate(lines):
                draw.text((nx, ny + i * line_h), ln, fill=note.color, font=f_note)


class Figure:
    def __init__(
        self,
        nrows: int = 1,
        ncols: int = 1,
        width: int = 1400,
        height: int = 900,
        suptitle: str = "",
        subtitle: str = "",
        scale: int = 2,
    ):
        self.nrows = nrows
        self.ncols = ncols
        self.width = width
        self.height = height
        self.suptitle = suptitle
        self.subtitle = subtitle
        self.scale = scale
        self.axes: List[List[Axes]] = [[Axes() for _ in range(ncols)] for _ in range(nrows)]

    def ax(self, r: int = 0, c: int = 0) -> Axes:
        return self.axes[r][c]

    def save(self, path: str) -> None:
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        W, H = self.width * self.scale, self.height * self.scale
        img = Image.new("RGB", (W, H), BG_FIG)
        draw = ImageDraw.Draw(img)

        top_offset = 24
        if self.suptitle:
            f_sup = _load_font(FONT_SANS_BOLD, 40)
            tw = draw.textlength(self.suptitle, font=f_sup)
            draw.text(((W - tw) / 2, 22), self.suptitle, fill=TITLE_ACCENT, font=f_sup)
            top_offset = 80
        if self.subtitle:
            f_sub = _load_font(FONT_SANS, 24)
            tw = draw.textlength(self.subtitle, font=f_sub)
            draw.text(((W - tw) / 2, 74), self.subtitle, fill=TEXT_MUTED, font=f_sub)
            top_offset = 114

        margin_x = 24
        margin_b = 22
        cell_w = (W - 2 * margin_x) // self.ncols
        cell_h = (H - top_offset - margin_b) // self.nrows

        for r in range(self.nrows):
            for c in range(self.ncols):
                bx0 = margin_x + c * cell_w
                by0 = top_offset + r * cell_h
                bx1 = bx0 + cell_w
                by1 = by0 + cell_h
                self.axes[r][c].render(img, (bx0, by0, bx1, by1))

        if self.scale > 1:
            img = img.resize((self.width, self.height), resample=Image.LANCZOS)
        img.save(path, format="PNG", optimize=True)


if __name__ == "__main__":
    # Quick smoke test
    fig = Figure(1, 2, width=1200, height=520, suptitle="DarkPlot Smoke Test", subtitle="2x supersampled PIL engine")
    xs = np.logspace(0, 2, 20)
    ax0 = fig.ax(0, 0)
    ax0.title = "Log-Log Scaling"
    ax0.xlabel = "Scale N"
    ax0.ylabel = "Residual Error ε(N)"
    ax0.xlog = True
    ax0.ylog = True
    ax0.plot(xs, 1.5 * xs ** (-2.0), color="cyan", marker="o", label="Observed O(N⁻²)")
    ax0.plot(xs, 1.5 * xs ** (-2.0) * 1.15, color="amber", dashed=True, label="Theory slope -2")
    ax0.note(0.05, 0.15, "Slope = -2.00\nR² = 1.000", color="emerald")

    ax1 = fig.ax(0, 1)
    ax1.title = "2D Field Heatmap"
    ax1.xlabel = "x"
    ax1.ylabel = "y"
    g = np.linspace(-2, 2, 32)
    X, Y = np.meshgrid(g, g)
    ax1.imshow(np.exp(-(X**2 + Y**2)), cmap="inferno", cbar_label="ΔR")
    os.makedirs("/tmp/darkplot_test", exist_ok=True)
    fig.save("/tmp/darkplot_test/smoke.png")
    print("OK: /tmp/darkplot_test/smoke.png")
