"""Add Unicode lookups for unmapped Type 1 math fonts in the XeLaTeX PDF.

Optional packaging step. Requires PyMuPDF, tested with 1.28.0.
    python docs/math_text.py built.pdf Planar-LJ-Crystallization.pdf
No page drawing instructions, font programs or equation positions change.
Only standard Computer Modern/AMS fonts with their built-in encoding
and no existing /ToUnicode map qualify. Use the TeX for exact formulas.
"""
from pathlib import Path
import argparse
import pymupdf

def mappings():
    ex = {}
    for start, text in [
        (0, "()[]⌊⌋⌈⌉{}⟨⟩|‖/\\()"), (18, "()[]⌊⌋⌈⌉{}⟨⟩/\\"),
        (32, "()[]⌊⌋⌈⌉{}⟨⟩/\\/\\"),
        (48, "⎛⎞⎡⎤⎣⎦⎢⎥⎧⎫⎩⎭⎨⎬⎪⏐⎝⎠⎜⎟⟨⟩"),
        (70, "⨆⨆∮∮⨀⨀⨁⨁⨂⨂∑∏∫⋃⋂⨄⋀⋁∑∏∫⋃⋂⨄⋀⋁∐∐"),
        (98, "ˆˆˆ˜˜˜[]⌊⌋⌈⌉{}√√√√√⎮┌‖↑↓⏟⏟⏞⏞⇑⇓")
    ]:
        ex.update(enumerate(text, start))
    sy = dict(enumerate("−·×∗÷⋄±∓⊕⊖⊗⊘⊙◯∘∙≍≡⊆⊇≤≥≼≽∼≈⊂⊃≪≫≺≻"
                        "←→↑↓↔↗↘≃⇐⇒⇑⇓⇔↖↙∝′∞∈∋△▽\u0338↦∀∃¬∅ℜℑ⊤⊥"
                        "ℵABCDEFGHIJKLMNOPQRSTUVWXYZ∪∩⊎∧∨⊢⊣⌊⌋⌈⌉{}⟨⟩|‖↕⇕\\≀"
                        "√∐∇∫⊔⊓⊑⊒§†‡¶♣♦♥♠"))
    bb = {63: "∅", 64: "∄", 91: "ˆ", 92: "ˆ", 93: "˜", 94: "˜"}
    bb.update(enumerate("𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ", 65))
    if (len(sy) != 128 or len(ex) != 128 or ex[88] != "∑"
            or ex[90] != "∫" or sy[114] != "∇" or bb[82] != "ℝ"):
        raise ValueError("Inconsistent font table")
    return {"CMEX10": ex, "CMSY10": sy, "MSBM10": bb}

def cmap(name, table):
    rows = [f"<{k:02X}> <{v.encode('utf-16-be').hex().upper()}>"
            for k, v in sorted(table.items())]
    code = ["/CIDInit /ProcSet findresource begin", "12 dict begin", "begincmap",
            f"/CMapName /{name}-UTF16 def", "/CMapType 2 def",
            "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
            "1 begincodespacerange", "<00> <FF>", "endcodespacerange"]
    for j in range(0, len(rows), 64):
        chunk = rows[j:j+64]
        code.extend([f"{len(chunk)} beginbfchar", *chunk, "endbfchar"])
    code.extend(["endcmap", "CMapName currentdict /CMap defineresource pop", "end", "end", ""])
    return "\n".join(code).encode("ascii")

def apply(source, dest):
    if source.resolve() == dest.resolve():
        raise ValueError("Use a separate output path")
    maps = mappings()
    with pymupdf.open(source) as pdf:
        for entry in sorted({f for page in pdf for f in page.get_fonts()}):
            num, _, kind, raw = entry[:4]
            name = raw.split("+")[-1]
            if (kind != "Type1" or name not in maps
                    or pdf.xref_get_key(num, "ToUnicode")[0] != "null"
                    or pdf.xref_get_key(num, "Encoding")[0] != "null"):
                continue
            idx = pdf.get_new_xref()
            pdf.update_object(idx, "<<>>")
            pdf.update_stream(idx, cmap(name, maps[name]))
            pdf.xref_set_key(num, "ToUnicode", f"{idx} 0 R")
            print("Added Unicode lookup for", name)
        pdf.save(dest, no_new_id=True)
    with pymupdf.open(source) as before, pymupdf.open(dest) as after:
        if len(before) != len(after) or before.get_toc() != after.get_toc():
            raise ValueError("Page count or outline changed")
        for a,b in zip(before,after):
            if (a.read_contents() != b.read_contents()
                    or a.get_pixmap().digest != b.get_pixmap().digest):
                raise ValueError(f"Page {a.number+1} changed")
        print("Checked content streams and rendering of",len(before),"pages")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    apply(args.source,args.output)
