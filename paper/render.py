"""Recreate the note and diagram from note.md. Requires reportlab and matplotlib."""
from pathlib import Path
from html import escape
import re
from matplotlib import get_data_path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parent
repo = 'https://github.com/MagicalGirlEclipseRequiem/prescribed-paths-lean'
intro, *pages = (root / 'note.md').read_text(encoding='utf8').split('\n## ')
fonts = Path(get_data_path()) / 'fonts/ttf'
for face, name in {'Book':'STIXGeneral','Bold':'STIXGeneralBol','Italic':'STIXGeneralItalic',
                   'BI':'STIXGeneralBolIta','Sans':'DejaVuSans','SB':'DejaVuSans-Bold',
                   'Mono':'DejaVuSansMono'}.items():
    fm.registerFont(TTFont(face, str(fonts / (name+'.ttf'))))
fm.registerFontFamily('Book',normal='Book',bold='Bold',italic='Italic',boldItalic='BI')
W,H=A4
m=68
w=W-2*m
ink,teal,grey,dark='#12273B','#006A69','#4E6173','#182833'
c=Canvas(str(root/'prescribed-paths.pdf'),pagesize=A4,invariant=1,pageCompression=1)
c.setTitle(intro.splitlines()[0][2:])
c.setAuthor('MagicalGirlEclipseRequiem')
c.setSubject('Graph theory. Partial results on Written on the Wall II, Conjecture 199')
c.setCreator('ReportLab | Prescribed paths')

def put(x,y,t,font='Book',size=11,col=ink,align='l'):
    c.setFillColor(HexColor(col))
    c.setFont(font,size)
    {'l':c.drawString,'r':c.drawRightString,'c':c.drawCentredString}[align](x,y,t)

def line(x,y,a,b,col='#C5D3D6',weight=.6):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(weight)
    c.line(x,y,a,b)

def dot(x,y,r,col):
    c.setFillColor(HexColor(col))
    c.circle(x,y,r,stroke=0,fill=1)

def block(x,y,a,b,col):
    c.setFillColor(HexColor(col))
    c.rect(x,y,a,b,stroke=0,fill=1)

def prose(t,y,size,lead,left=0,right=0,color=dark):
    myvars=r'(?<![\w./])([GMBNVPJSTCYRUXDabdfgiknpqruzακτ])(?![\w/₁ₚᵢ])'
    s=escape(t)
    if 'https://' not in t and chr(96) not in t:
        s=re.sub(myvars,r'<i>\1</i>',s)
        s=re.sub(r'(?<![\w.])A(?=[,.]| =| sees| to u| to a| in G| ∪|\))',r'<i>A</i>',s)
    s=s.replace('Figure 1.  The edge ad','Figure 1.  The edge <i>ad</i>')
    s=re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',s)
    s=re.sub(r'\*([^*]+)\*',r'<i>\1</i>',s)
    s=re.sub(r'\[([^\]]+)\]\((https?[^)]+)\)',rf'<link href="\2" color="{teal}"><u>\1</u></link>',s)
    tick=chr(96)
    s=re.sub(tick+'([^'+tick+']+)'+tick,r'<font name="Mono" size="9">\1</font>',s)
    s=re.sub(r'([UX])[₁ₚᵢ]',lambda z: '<i>'+z[1]+'</i><sub>'+{'₁':'1','ₚ':'p','ᵢ':'i'}[z[0][1]]+'</sub>',s)
    p=Paragraph(s,ParagraphStyle('P',fontName='Book',fontSize=size,leading=lead,
         textColor=HexColor(color),splitLongWords=0))
    _,h=p.wrap(w-left-right,H)
    p.drawOn(c,m+left,y-h)
    return y-h

def groups(y):
    y-=4
    items=['<svg xmlns="http://www.w3.org/2000/svg" width="780" height="172" viewBox="0 0 460 101">',
           '<title>Four independent triples joined to four groups of a single clique</title>',
           '<rect width="460" height="101" fill="#ffffff"/>']
    def rect(x,yy,a,b,col):
        block(m+x,y-yy-b,a,b,col)
        items.append(f'<rect x="{x}" y="{yy}" width="{a}" height="{b}" fill="{col}"/>')
    def txt(x,yy,t,col):
        put(m+x,y-yy,t,'SB',8.3,col,'c')
        items.append(f'<text x="{x}" y="{yy}" text-anchor="middle" fill="{col}" font-family="sans-serif" font-size="8.3" font-weight="bold">{t}</text>')
    rect(0,49,w,51,ink)
    txt(w/2,92,'U    /    ONE CLIQUE ACROSS ALL FOUR GROUPS','#FFFFFF')
    for j in range(4):
        x=w*(j+.5)/4
        txt(x,9,'X'+str(j+1),teal)
        for a in (-15,0,15):
            for b in (-25,0,25):
                line(m+x+a,y-21,m+x+b,y-49,'#94BDBA',.75)
                items.append(f'<line x1="{x+a}" y1="21" x2="{x+b}" y2="49" stroke="#94BDBA" stroke-width=".75"/>')
        for a in (-15,0,15):
            dot(m+x+a,y-21,3.7,teal)
            items.append(f'<circle cx="{x+a}" cy="21" r="3.7" fill="{teal}"/>')
        rect(x-47,55,94,23,'#EAF4F2')
        txt(x,70,'U'+str(j+1)+'  (7 vertices)',ink)
    (root/'groups.svg').write_text('\n'.join(items+['</svg>'])+'\n',encoding='utf-8',newline='\n')
    return prose('Figure 2.  Each point of a triple sees every vertex in its corresponding group. The four groups together form a single clique.',y-111,9.6,12,color=grey)-10

def crossing(y):
    y-=45
    xx=lambda i: m+w*(i+1)/14
    line(xx(0),y,xx(12),y,grey,1.2)
    c.setStrokeColor(HexColor(teal))
    c.setLineWidth(1.3)
    c.bezier(xx(0),y,xx(0)+15,y+54,xx(6)-15,y+54,xx(6),y)
    for i in range(13):
        if i in (3,8,11): block(xx(i)-3.8,y-3.8,7.6,7.6,ink)
        else: dot(xx(i),y,3.6,teal if i in (0,6) else grey)
    for i,s in [(0,'a'),(3,'f'),(6,'d')]: put(xx(i),y-17,s,'Italic',12,ink,'c')
    put(xx(9.9),y+23,'Squares denote roots','Sans',8.8,grey,'c')
    return prose('Figure 1.  The edge ad crosses the first root f. Only the relevant path edges and this one additional edge are shown.',y-25,9.6,12,color=grey)-8

for i,page in enumerate(pages,1):
    heading,body=page.split('\n',1)
    c.bookmarkPage('s'+str(i))
    c.addOutlineEntry(heading,'s'+str(i))
    put(m,H-37,'GRAPH THEORY    /    RESEARCH NOTE','SB',8,teal)
    put(W-m,H-37,'WOW II   ·   199' if i==1 else 'Prescribed paths in graphs with small induced trees','Sans',8,grey,'r')
    line(m,H-48,W-m,H-48)
    line(m,47,W-m,47)
    put(m,30,'MagicalGirlEclipseRequiem    /    v1.0.0    /    January 2027','Sans',8,grey)
    put(W-m,30,f'{i}   /   {len(pages)}','SB',8.3,teal,'r')
    y=H-69
    if i==1:
        put(m,y-21,'Prescribed paths in graphs','Bold',28.8)
        put(m,y-53,'with small induced trees','Bold',28.8)
        put(m,y-80,'MagicalGirlEclipseRequiem','SB',10,ink)
        put(W-m,y-80,'Lean 4 formalization   ·   January 2027','Sans',9.4,grey,'r')
        y-=101
    else:
        num,head=heading.split('. ',1)
        put(m,y-16,num.zfill(2),'SB',11,teal)
        put(m+29,y-17,head,'Bold',18.8 if len(head)<48 else 17.2)
        y-=36
    size,lead,gap={1:(12.6,17.25,10),2:(13.05,18.45,14),3:(13.1,18.5,13),
                   4:(12.95,17.9,13),5:(12.0,16.05,10),6:(12.65,17.7,12),
                   7:(13.05,18.1,12),8:(12.2,16.6,9)}[i]
    refs=False
    for t in body.strip().split('\n\n'):
        if t.startswith('!['):
            y=groups(y)
        elif t.startswith('### '):
            put(m,y-12,t[4:],'Bold',14.7,ink)
            y-=23
            refs=True
        elif t.startswith('> '):
            eq,n=(t[2:].rsplit('     ',1) if re.search(r'\(\d\)$',t) else (t[2:],''))
            put(W/2,y-16,eq.strip(),'Book',15.8,teal,'c')
            if n: put(W-m,y-16,n.strip(),'Book',11,grey,'r')
            y-=30
        elif t.startswith('- '):
            for item in t.split('\n'):
                dot(m+4,y-7,1.6,teal)
                y=prose(item[2:],y,size,lead,left=14)-2.3
            y-=gap-4
        elif refs:
            y=prose(t,y,10.85,14.2,color=grey)-7
        elif t.startswith('**Abstract.'):
            y=prose(t,y,12.0,16.15,color=grey)-15
            put(m,y-12,heading,'Bold',15)
            y-=22
        elif t.startswith('**Theorem '):
            launch=y
            y=prose(t,y-5,size,lead,13,6)-6
            block(m,y,2.2,launch-y,teal)
            y-=gap
        else:
            y=prose(t,y,size,lead)-gap
            if i==5 and t.startswith('**A shortest'): y=crossing(y)
    if i==8:
        put(m,y-10,'github.com/MagicalGirlEclipseRequiem/prescribed-paths-lean','SB',9,teal)
        c.linkURL(repo,(m,y-13,m+fm.stringWidth(repo.removeprefix('https://'),'SB',9),y+1),relative=0)
        y-=13
    print(i,round(y,1))
    c.showPage()
c.save()
