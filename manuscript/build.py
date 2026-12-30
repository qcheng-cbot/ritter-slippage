"""Rebuild the 195-page manuscript. Use typst 0.15.2 and PyMuPDF 2.3."""
from pathlib import Path
import tempfile
import pymupdf as pdf
import typst
import sys

if not __debug__:
    raise RuntimeError("Please run without -O to check the manuscript.")
source = Path(__file__).resolve().parent
title = "The slippage threshold and round-trip costs under transient square-root impact"
dest = source.parent / "Ritter-Slippage.pdf"
plan = [
    ("overview/result", "The threshold and the range of average costs", 8),
    ("overview/lag", "The 131,072-cell lower certificate", 7),
    ("related/concise", "A shorter proof of computability", 12),
    ("paper/threshold", "Main paper and universal upper certificate", 75),
    ("related/constant", "Two constant rates", 8),
    ("related/marginal", "Two or more additional trading blocks", 15),
    ("related/orders", "The number of speed levels", 17),
    ("related/ramp", "Continuity and variation constraints", 16),
    ("related/grid-rate", "Projection estimate on equal grids", 14),
    ("related/grid-floor", "Lower bound on the uniform grid error", 12),
    ("overview/weave", "Regularity and improved grid estimates", 11),
]


def build():
    doc = pdf.open()
    toc, traces, external = [], [], []
    for stem, label, count in plan:
        path = source / (stem + ".typ")
        try:
            data, warnings = typst.compile_with_warnings(str(path))
        except typst.TypstError as e:
            raise SystemExit(e.diagnostic)
        for w in warnings:
            print(w.diagnostic, file=sys.stderr)
        assert not warnings, stem
        with pdf.open(stream=data, filetype='pdf') as other:
            assert len(other) == count, (stem, len(other))
            offset = len(doc)
            print(stem, offset+1, "to", offset+count, flush=True)
            traces.extend("".join(p.get_text().split()) for p in other)
            external.extend(k["uri"] for p in other for k in p.get_links() if k["kind"] == pdf.LINK_URI)
            toc.append([1, label, offset+1])
            for depth, name, page in other.get_toc():
                if page >= 1:
                    toc.append([min(depth+1, toc[-1][0]+1), name, offset+page])
            doc.insert_pdf(other, links=True)
    doc.set_toc(toc, collapse=1)
    doc.set_page_labels([dict(startpage=0, prefix="", style="D", firstpagenum=1)])
    doc.set_metadata(dict(title=title, author="Cheng Qian",
        subject="Preprint. OpenAI Codex generated the derivations, searches, Lean proofs, tests and manuscript.",
        keywords="mathematical finance, transient impact, slippage, execution costs, Lean 4"))
    with tempfile.TemporaryDirectory(dir=source) as tmp:
        file = Path(tmp) / dest.name
        doc.save(file, garbage=4, deflate=True, no_new_id=True)
        doc.close()
        with pdf.open(file) as check:
            assert len(check) == 195
            assert ["".join(p.get_text().split()) for p in check] == traces
            assert all(1 <= p <= len(check) for d, n, p in check.get_toc())
            links = [k for p in check for k in p.get_links()]
            assert sorted(k["uri"] for k in links if k["kind"] == pdf.LINK_URI) == sorted(external)
            assert all(u.startswith('https://') for u in external)
            for p in check:
                assert min(p.get_pixmap(matrix=pdf.Matrix(.24, .24), alpha=False).samples) < 120
                assert "�" not in p.get_text()
            print(len(check), "pages,", len(toc), "bookmarks,", len(links), "links. Verification passed.")
        file.replace(dest)


if __name__ == "__main__":
    build()
