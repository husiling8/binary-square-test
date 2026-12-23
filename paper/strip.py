"""Regenerate the vector figure with Python and ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import os
fonts = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
pdfmetrics.registerFont(TTFont("Label", str(fonts / "timesi.ttf")))
pdfmetrics.registerFont(TTFont("Number", str(fonts / "times.ttf")))
c = Canvas("strip.pdf", pagesize=(394,111), invariant=True, initialFontName="Label")
c.setTitle("A strip with five columns")
c.setAuthor("Lanqing")
ink, shade = HexColor("#14212a"), HexColor("#32637a")
def segment(x,y,X,Y,color=ink,lw=.72):
    c.setStrokeColor(color)
    c.setLineWidth(lw)
    c.line(x,y,X,Y)
def label(x,y,t,sz=10,style="Times-Italic"):
    c.setFont("Label" if style=="Times-Italic" else "Number",sz)
    c.setFillColor(ink)
    c.drawCentredString(x,y,t)
def dot(x,y):
    c.setFillColor(ink)
    c.circle(x,y,1.75,stroke=0,fill=1)
def arrow(x,y,dx,dy):
    c.setFillColor(ink)
    p=c.beginPath()
    p.moveTo(x,y)
    for s in (-1,1):
        p.lineTo(x-5*dx+s*1.55*dy,y-5*dy-s*1.55*dx)
    p.close()
    c.drawPath(p,fill=1,stroke=0)
c.setDash(3,2.4)
segment(27,54,197,88,shade,.8)
segment(197,88,367,54,shade,.8)
c.setDash()
segment(27,54,367,54)
for x in (27,367):dot(x,54)
label(16,50.5,'A',11)
label(378,50.5,'B',11)
for i in range(5):
    x=61+68*i
    segment(x,20,x,88)
    dot(x,20);dot(x,88)
    arrow(x,79,0,1);arrow(x+25,54,1,0)
    c.setFillColorRGB(1,1,1);c.setStrokeColor(ink);c.setLineWidth(.85)
    c.rect(x-9,45,18,18,stroke=1,fill=1)
    label(x,50.5,'R',10.5)
    label(x,5,'z',10);label(x+5,3,str(i+1),7,'Times-Roman');label(x+6,10,'−',7,'Times-Roman')
    label(x,96,'z',10);label(x+5,94,str(i+1),7,'Times-Roman');label(x+6,101,'+',7,'Times-Roman')
c.showPage()
c.save()
