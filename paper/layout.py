"""Add running headings and page numbers to the TeX proof. Requires pypdf and reportlab."""
import io
import sys
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

src, out = map(Path, sys.argv[1:])
doc = PdfReader(src)
assert len(doc.pages) == 6
writer = PdfWriter()
chapters = ['Results', 'Lattice estimate', 'Two slopes', 'Large cofactors',
            'Dyadic comparison', 'Second-order bound']
for i, page in enumerate(doc.pages):
    width, height = float(page.mediabox.width), float(page.mediabox.height)
    buf = io.BytesIO()
    c = Canvas(buf, pagesize=(width, height), invariant=True)
    dark = HexColor('#163e46')
    grey = HexColor('#4b6166')
    l = 82.205
    r = width-l
    c.setFillColor(dark)
    c.setFont('Helvetica-Bold', 8.5)
    c.drawString(l, height-46, 'PROBLEM 49    /    NUMBER THEORY')
    c.setFont('Helvetica', 8.5)
    c.drawRightString(r, height-46, 'AI-assisted working paper    /    Unrefereed')
    c.setStrokeColor(HexColor('#93b2b5'))
    c.setLineWidth(.65)
    c.line(l, height-54, r, height-54)
    c.line(l, 55, r, 55)
    c.setFillColor(grey)
    c.setFont('Helvetica', 8.5)
    c.drawString(l, 40, 'github.com/wanli1145/erdos-49')
    c.setFont('Helvetica-Bold', 8.5)
    c.drawRightString(r, 40, f'{chapters[i]}     /     {i+1} of 6')
    c.showPage()
    c.save()
    buf.seek(0)
    page.merge_page(PdfReader(buf).pages[0])
    writer.add_page(page)
    writer.add_outline_item(chapters[i], i)
writer.add_metadata({'/Title':'A dyadic reduction for increasing totient chains',
                    '/Author':'wanli1145 research repository',
                    '/Subject':'Erdős problem 49, partial results, 15 December 2026'})
with out.open('wb') as f:
    writer.write(f)
pdf = PdfReader(out)
assert len(pdf.pages)==6
print('page, characters, annotations')
for i,pg in enumerate(pdf.pages, 1):
    t = pg.extract_text()
    assert 'AI-assisted working paper' in t and f'{i} of 6' in t
    assert '/Users/' not in t
    print(i, len(t),len(pg.get('/Annots',[])))
