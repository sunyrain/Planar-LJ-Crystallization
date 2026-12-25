# SPDX-License-Identifier: CC-BY-4.0
"""Typeset the research note with ReportLab and pdfLaTeX."""

import os
import shutil
import subprocess
import tempfile
from math import atan2, cos, pi, sin
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent


def diagram(path):
    c = Canvas(str(path), pagesize=(392, 102), invariant=True)
    ink = HexColor("#173552")
    green = HexColor("#11695e")
    ochre = HexColor("#a16429")
    c.setLineCap(1)
    c.setLineJoin(1)
    for sign, shade in ((-1, "#e2edf5"), (1, "#e2f1ec")):
        def at(x, side=sign):
            return 196 + side * x

        solid = c.beginPath()
        solid.moveTo(at(0), 37)
        solid.curveTo(at(68), 16, at(111), 9, at(156), 16)
        solid.lineTo(at(156), 96)
        solid.lineTo(at(0), 96)
        solid.close()
        c.setFillColor(HexColor(shade))
        c.drawPath(solid, stroke=0, fill=1)
        cap = c.beginPath()
        cap.moveTo(at(0), 37)
        cap.curveTo(at(34), 26.5, at(61.75), 19.5, at(86.625), 16)
        cap.lineTo(at(0), 61)
        cap.close()
        c.setFillColor(HexColor("#fae3c5"))
        c.drawPath(cap, stroke=0, fill=1)
        c.setStrokeColor(ink)
        c.setLineWidth(1.6)
        c.bezier(at(0), 37, at(68), 16, at(111), 9, at(156), 16)
        c.setStrokeColor(ochre)
        c.setLineWidth(1.2)
        c.setDash(4, 3)
        c.line(at(86.625), 16, at(0), 61)
        c.setDash()
        c.setFillColor(ink)
        c.circle(at(86.625), 16, 2.2, stroke=0, fill=1)
    c.setLineWidth(1.6)
    c.setStrokeColor(ink)
    c.line(196, 37, 196, 96)

    def arrow(x, y, xx, yy, color, width=1.3):
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.line(x, y, xx, yy)
        theta = atan2(yy - y, xx - x)
        for angle in (theta + 0.44, theta - 0.44):
            c.line(xx, yy, xx - 6 * cos(angle), yy - 6 * sin(angle))

    arrow(196, 37, 196, 89, green, 1.7)
    arrow(196, 76, 249, 76, green)
    arrow(59, 13.89, 85, 13.57, ink)
    arrow(307, 13.57, 333, 13.89, ink)
    for y in (37, 61):
        c.setFillColor(ink if y == 37 else ochre)
        c.circle(196, y, 2.5, stroke=0, fill=1)
    for t, x, y, col, size in [
        ("i", 93, 57, ink, 18),
        ("j", 299, 57, ink, 18),
        ("d", 185, 83, green, 13),
        ("n", 258, 73, green, 13),
        ("y", 196, 23, ink, 13),
        ("y + td", 169, 62, ochre, 13),
    ]:
        c.setFillColor(col)
        c.setFont("Times-Italic", size)
        c.drawCentredString(x, y, t)
    c.setFont("Helvetica", 9)
    c.setFillColor(HexColor("#536678"))
    c.drawCentredString(196, 4, "Vacuum")
    c.showPage()
    c.save()


def projection(path):
    """Project one point of a unit circular sector onto the hexagon side."""
    c = Canvas(str(path), pagesize=(210, 118), invariant=True)
    ink, green, ochre = map(HexColor, ("#173552", "#11695e", "#a16429"))
    x, y, radius, u = 13, 14, 174, pi / 13
    foot = x + radius * cos(pi / 6)
    px, py = x + radius * cos(u), y + radius * sin(u)
    top = y + radius / 2
    c.setLineCap(1)
    sector = c.beginPath()
    sector.moveTo(x, y)
    sector.lineTo(foot, y)
    sector.lineTo(foot, top)
    sector.close()
    c.setFillColor(HexColor("#e2edf5"))
    c.drawPath(sector, stroke=0, fill=1)
    c.setStrokeColor(ink)
    c.setLineWidth(.9)
    c.line(x, y, x + radius, y)
    c.line(x, y, foot, top)
    c.line(x, y, px, py)
    c.setStrokeColor(green)
    c.setLineWidth(1.3)
    c.arc(x - radius, y - radius, x + radius, y + radius, 0, 30)
    c.setLineWidth(2)
    c.setStrokeColor(ink)
    c.line(foot, y, foot, top)
    c.setStrokeColor(ochre)
    c.setLineWidth(2.2)
    c.line(foot, py, px, py)
    for xx, yy, col in ((x, y, ink), (foot, top, ink), (foot, py, ochre), (px, py, ochre)):
        c.setFillColor(col)
        c.circle(xx, yy, 2.3, stroke=0, fill=1)
    c.setLineWidth(.7)
    c.setStrokeColor(green)
    c.arc(x - 41, y - 41, x + 41, y + 41, 0, u * 180 / pi)
    for label, xx, yy, col in [
        ("O", 6, 3, ink), ("b", foot, 2, ink), ("X", px + 10, py - 2, ochre),
        ("Y", foot - 9, py + 3, ochre), ("Z", foot + 4, top + 5, ink),
        ("u", x + 55, y + 3, green), ("a - u", 97, 44, green),
    ]:
        c.setFillColor(col)
        c.setFont("Times-Italic", 12)
        c.drawCentredString(xx, yy, label)
    c.showPage()
    c.save()


def coating(path):
    """Two exact n = 3 profiles and a layer drawn along inward normals."""
    from cmath import exp

    c = Canvas(str(path), pagesize=(436, 130), invariant=True)
    ink, green, ochre, guide = [HexColor(v) for v in
                               ("#173552", "#11695e", "#a16429", "#70889a")]
    r = .19
    scale = 54

    def point(x, u, label=1, depth=0):
        a, b = exp(1j*u), r*label*exp(-2j*u)
        normal = a-2*b
        w = a+b-depth*normal/abs(normal)
        return x+scale*w.real, 65+scale*w.imag

    def stroke(points, color, width, fill=None):
        p = c.beginPath()
        p.moveTo(*points[0])
        for xy in points[1:]:
            p.lineTo(*xy)
        if fill:
            p.close()
            c.setFillColor(fill)
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.drawPath(p, stroke=1, fill=int(bool(fill)))

    c.setLineJoin(1)
    c.setLineCap(1)
    for x, label, col in [(81, 1, ink), (81, -1, green), (301, 1, ink)]:
        stroke([point(x, j*pi/320, label) for j in range(641)],
               col, 1.6, HexColor("#e2edf5") if x == 301 else None)
    left, right = [point(81, 0, z)[0] for z in (-1, 1)]
    for x, col in [(left, green), (right, ink)]:
        stroke([(x, 37), (x, 96)], col, .8)
        c.setFillColor(col)
        c.circle(x, 65, 2.2, stroke=0, fill=1)
    stroke([(left, 65), (right, 65)], ochre, 2)
    stroke([(right+3, 65), (195, 65)], guide, .9)
    stroke([(189, 68), (195, 65), (189, 62)], guide, .9)
    c.setFillColor(ochre)
    c.setFont("Times-Italic", 12)
    c.drawCentredString((left+right)/2, 73, "2r")
    c.setFillColor(ink)
    c.drawString(159, 73, "normal")
    c.setFont("Times-Roman", 11)
    c.setFillColor(green)
    c.drawString(5, 110, "z = -1")
    c.setFillColor(ink)
    c.drawString(5, 12, "z = 1")
    c.setStrokeColor(HexColor("#d8e0e8"))
    c.setLineWidth(.6)
    c.line(216, 12, 216, 118)
    arc = [j*.36/80 for j in range(-80, 81)]
    stroke([point(301, t) for t in arc]+[point(301, t, depth=.13) for t in reversed(arc)],
           ochre, 1.1, HexColor("#f8c98f"))
    stroke([point(301, .175, depth=.065), (382, 93), (392, 93)], ochre, .9)
    c.setFillColor(ochre)
    c.drawString(396, 90, "layer")
    c.setFillColor(ink)
    c.drawCentredString(298, 62, "z = 1")
    c.showPage()
    c.save()


def build():
    name = "Sharp-Orientations"
    out = ROOT / "output" / "pdf"
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1798156800", FORCE_SOURCE_DATE="1")
    with tempfile.TemporaryDirectory(prefix="orientations-") as tmp:
        folder = Path(tmp)
        diagram(folder / "contact.pdf")
        projection(folder / "projection.pdf")
        coating(folder / "coating.pdf")
        shutil.copyfile(ROOT / (name + ".tex"), folder / (name + ".tex"))
        for _ in range(2):
            proc = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", name + ".tex"],
                check=False, cwd=folder, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if proc.returncode:
                print(proc.stdout[-2500:])
                proc.check_returncode()
        for line in proc.stdout.splitlines():
            if "warning" in line.lower() or "Overfull" in line:
                raise RuntimeError(line)
            if "Output written" in line:
                print(line)
        shutil.copyfile(folder / (name + ".pdf"), out / (name + ".pdf"))


if __name__ == "__main__":
    build()
