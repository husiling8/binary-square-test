"""Ordered stacking. Rebuild with Python, ReportLab and Times New Roman."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import os
fonts=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
pdfmetrics.registerFont(TTFont("T",str(fonts/"timesi.ttf")))
c=Canvas("stack.pdf",pagesize=(394,140),invariant=True,initialFontName="T")
c.setAuthor("Lanqing")
c.setTitle("Ordered stacking of two strips")
ink=HexColor("#14212a")
steel=HexColor("#32637a")
def line(x,y,X,Y,color=ink,w=.78):
    c.setStrokeColor(color)
    c.setLineWidth(w)
    c.line(x,y,X,Y)
def txt(x,y,t,col=ink,size=11):
    c.setFont("T",size)
    c.setFillColor(col)
    c.drawCentredString(x,y-3.5,t)
def dot(x,y):
    c.setFillColor(ink)
    c.circle(x,y,1.65,stroke=0,fill=1)
def arrow(x,y,d,col=ink):
    p=c.beginPath()
    p.moveTo(x,y)
    p.lineTo(x-1.85,y-5.2*d)
    p.lineTo(x+1.85,y-5.2*d)
    p.close()
    c.setFillColor(col)
    c.drawPath(p,stroke=0,fill=1)
for y,lab in [(128,'h + k'),(108,'h'),(88,'h − k'),(70,'0'),(50,'−k'),(12,'−(h + k)')]:
    c.setDash(2.8,2)
    line(25 if y in [70,88] else 308,y,330,y,steel,.65)
    c.setDash()
    txt(360,y,'y = '+lab,steel,10)
for y in [50,108]:
    line(25,y,308,y)
    for x in (25,308):
        dot(x,y)
        line(x,y,x,70,steel,1)
        arrow(x,73 if y>70 else 67,-1 if y>70 else 1,steel)
        txt(x+(-10 if x==25 else 10), (70+y)/2+(8 if y>70 else 0),'h' if y>70 else 'k',steel)
        dot(x,70)
for x in [60,131,202,273]:
    line(x,12,x,128)
    dot(x,12)
    dot(x,128)
    c.setStrokeColor(steel)
    c.setFillColor(white)
    c.circle(x,88,2.45,stroke=1,fill=1)
    for y in [34,81,124]:
        arrow(x,y,1)
    for y,ch in [(50,'R'),(108,'P')]:
        c.setStrokeColor(ink)
        c.setFillColor(white)
        c.rect(x-9,y-8.5,18,17,stroke=1,fill=1)
        txt(x,y,ch)
        c.saveState()
        c.translate(x+23,y)
        c.rotate(-90)
        arrow(0,0,1)
        c.restoreState()
c.showPage()
c.save()
