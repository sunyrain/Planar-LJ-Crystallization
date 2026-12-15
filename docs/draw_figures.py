"""Regenerate the schematic README figures with Python 3, using no packages."""

from math import cos, sin, pi, sqrt
from pathlib import Path
from xml.sax.saxutils import escape

OUT = Path(__file__).resolve().parent / "figures"
INK, TEAL, RUST = "#14334b", "#007973", "#bf561e"
PAPER, RULE = "#f8fafb", "#c8d7df"
FONT = "Arial, Microsoft YaHei, PingFang SC, Noto Sans CJK SC, sans-serif"


def text(x, y, s, size=27, color=INK, anchor="middle", weight=600):
    return (f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
            f'font-weight="{weight}" fill="{color}">{escape(s)}</text>')


def line(x, y, x2, y2, color=RULE, width=2, dash=""):
    style = f' stroke-dasharray="{dash}"' if dash else ""
    return (f'<path d="M{x:g} {y:g}L{x2:g} {y2:g}" stroke="{color}" '
            f'stroke-width="{width}"{style}/>')


def points(coords):
    return " ".join(f"{x:.2f},{y:.2f}" for x, y in coords)


def circle(x, y, r, fill, edge="none", width=1):
    return (f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" '
            f'stroke="{edge}" stroke-width="{width}"/>')


def save(name, lang, h, title, desc, items):
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{h}" '
        f'viewBox="0 0 1120 {h}" role="img" aria-labelledby="title desc" xml:lang="{lang}">',
        f'<title id="title">{escape(title)}</title>',
        f'<desc id="desc">{escape(desc)}</desc>',
        f'<rect width="1120" height="{h}" fill="{PAPER}"/>',
        f'<g font-family="{FONT}">', *items, "</g>", "</svg>", "",
    ]
    suffix = "" if lang == "en" else "-zh"
    (OUT / f"{name}{suffix}.svg").write_bytes("\n".join(svg).encode("utf-8"))


def lattice(cx, side, angle, color):
    """One half or all of a triangular grid. The outline is illustrative."""
    d, cy = 27, 226
    nodes = {}
    for j in range(-10, 11):
        for i in range(-10, 11):
            u, v = d * (i + j / 2), d * j * sqrt(3) / 2
            x = u * cos(angle) - v * sin(angle)
            # Independent translations bring the two rows near the interface.
            x += {-1: 2, 0: 0, 1: -9.5}[side]
            y = u * sin(angle) + v * cos(angle)
            if side and x * side < 11:
                continue
            if abs(y) <= 133 and sqrt(3) * abs(x) + abs(y) <= 268:
                nodes[i, j] = (cx + x, cy + y)

    bonds = []
    for (i, j), p in nodes.items():
        for q in ((i + 1, j), (i, j + 1), (i + 1, j - 1)):
            if q in nodes:
                bonds.append("M" + points([p, nodes[q]]))
    yield f'<g fill="{color}">'
    yield f'<path d="{"".join(bonds)}" stroke="{color}" stroke-opacity=".30" stroke-width="1.55"/>'
    for x, y in nodes.values():
        yield f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4.35"/>'
    yield "</g>"

    # Select actual six-neighbour stars of the grid, with no rotation of the inset.
    for s in ([side] if side else [-1, 1]):
        x, y = min(nodes.values(), key=lambda p: (p[0]-cx-80*s)**2 + (p[1]-cy)**2)
        neighbours = [(x+d*cos(angle+k*pi/3), y+d*sin(angle+k*pi/3)) for k in range(6)]
        assert all(any(abs(a-u)+abs(b-v) < 1e-6 for u, v in nodes.values())
                   for a, b in neighbours)
        yield circle(x, y, 36, "#ffffff", color, 1.6)
        yield (f'<polygon points="{points(neighbours)}" fill="{color}" fill-opacity=".10" '
               f'stroke="{color}" stroke-width="2.5"/>')
        for a, b in neighbours:
            yield line(x, y, a, b, color, 2.5)
            yield circle(a, b, 5.8, color)
        yield circle(x, y, 7, color, "#ffffff", 1.6)
        yield text(cx + 220*s, cy + 10, "30°" if angle else "0°", 30, color)
        yield line(cx + 181*s, cy, cx + 155*s, cy, color, 2)


def orientations(lang):
    zh = lang != "en"
    items = [line(560, 35, 560, 385)]
    for cx, label in [(280, "两种晶向" if zh else "Two orientations"),
                      (840, "共同晶向" if zh else "One orientation")]:
        items.append(text(cx, 51, label, 32))
        # A rounded, sixfold-symmetric envelope, not a computed Wulff contour.
        items.append(f'<path transform="translate({cx},226)" '
                     'd="M-60 -149H60 Q86 -149 99 -126.5L159 -22.5 Q172 0 159 22.5'
                     'L99 126.5 Q86 149 60 149H-60 Q-86 149 -99 126.5L-159 22.5'
                     'Q-172 0 -159 -22.5L-99 -126.5 Q-86 -149 -60 -149Z" '
                     'fill="#ffffff" stroke="#90a8b6" stroke-width="2.2"/>')
    items += [line(280, 77, 280, 375, INK, 2.8, "7 6")]
    items.extend(lattice(280, -1, 0, TEAL))
    items.extend(lattice(280, 1, pi / 6, RUST))
    items.extend(lattice(840, 0, 0, TEAL))
    save("orientations", lang, 412,
         "局部有序与共同晶向" if zh else "Local order and common orientation",
         "左边的两个近邻六边形相差 30°，右边的两个方向相同。轮廓仅作示意。" if zh else
         "The highlighted neighbour shells differ by 30 degrees on the left and agree "
         "on the right. Both outlines are schematic.", items)


def margin(lang):
    zh = lang != "en"
    items = []
    # For T > 0, one block is T/24. Show the two guaranteed bounds.
    x, pitch, width = 366, 173, 164
    for y, n, label, sign, color in (
        (37, 4, "内部代价" if zh else "Interior cost", "≥ T/6", INK),
        (115, 3, "外表面节能" if zh else "Surface saving", "< T/8", RUST),
    ):
        items += [text(43, y+35, label, 27, INK, "start"),
                  text(x-32, y+35, sign, 29, color, "end")]
        for i in range(n):
            tone = TEAL if i == 3 else color
            items.append(f'<rect x="{x+i*pitch}" y="{y}" width="{width}" '
                         f'height="52" rx="5" fill="{tone}"/>')
    a, b = x+3*pitch, x+3*pitch+width
    items += [
        line(a, 97, a, 180, TEAL, 2, "5 5"), line(b, 97, b, 180, TEAL, 2, "5 5"),
        line(a, 180, b, 180, TEAL, 3), line(a, 170, a, 182, TEAL, 3),
        line(b, 170, b, 182, TEAL, 3),
        text(43, 229, "每格 = T / 24" if zh else "One block = T / 24", 24, "#496476", "start", 400),
        text((a+b)/2, 144, "T / 24", 27, TEAL),
        text(b, 229, "净代价至少为一格" if zh else "Net cost of at least one block", 26, TEAL, "end"),
    ]
    save("margin", lang, 265,
         "取向变化的净代价" if zh else "The net cost of changing orientation",
         "当 T 大于零时，内部代价至少四格，外表面节能小于三格。每格代表 T/24。" if zh else
         "For positive T, the cost is at least four blocks and the saving is below "
         "three. Each block represents T/24.", items)


def surface(lang):
    zh = lang != "en"
    items = [line(560, 34, 560, 296)]
    d, y0, shift = 53, 155, 50
    for cx, label, move in [(280, "冻结晶格" if zh else "Frozen lattice", False),
                            (840, "表层外移" if zh else "Trial displacement", True)]:
        items.append(text(cx, 50, label, 32))
        for j in range(4):
            y = y0 + d*j*sqrt(3)/2
            for i in range(9-j%2):
                x = cx + d*(i-4+(j%2)/2)
                if j != 0:
                    items.append(circle(x, y, 9, TEAL))
                elif move:
                    items.append(circle(x, y, 9, PAPER, RUST, 2))
                    items.append(line(x, y-12, x, y-shift+16, RUST, 2.6))
                    items.append(f'<path d="M{x-6} {y-shift+24}l6 -10 6 10Z" fill="{RUST}"/>')
                    items.append(circle(x, y-shift, 10, RUST))
                else:
                    items.append(circle(x, y, 10, RUST))
    save("surface", lang, 338,
         "表面松弛试探构型" if zh else "Trial displacement of a surface layer",
         "两边的内部晶格相同。右侧外层原子沿法向外移，位移已放大。" if zh else
         "The interiors agree. On the right the outer row moves along the outward "
         "normal. The displacement is exaggerated.", items)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for language in ("en", "zh-CN"):
        orientations(language)
        margin(language)
        surface(language)
