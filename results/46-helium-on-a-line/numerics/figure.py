# draws the figure of the paper :  python3 figure.py f.bin figure.png
import sys, numpy as np
from PIL import Image, ImageDraw, ImageFont
W,H=1800,1200; im=np.fromfile(sys.argv[1],np.uint8).reshape(H,W)
f=im.astype(int); g=f[:,::-1]; M=14
def coul(n,M):
    t=np.clip(n/10,0,1)[...,None]; a=np.array([226,236,247.]); b=np.array([24,62,120.]); c=a+(b-a)*t**.8; c[n>=M]=[214,96,20]; return c
def image(n,dedans,M):
    c=coul(n,M); c[~dedans]=[255,255,255]; return c.astype(np.uint8)
d=f<255
A=image(f,d,M); n2=np.minimum(f,g); B=image(n2,d,9)
def cadre(a,titre):
    L,T,R,Bo=112,66,14,74; P=Image.new('RGB',(W+L+R,H+T+Bo),'white'); P.paste(Image.fromarray(a),(L,T)); D=ImageDraw.Draw(P); fo=ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf',40); fi=ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSerif-Italic.ttf',40) if __import__('os').path.exists('/usr/share/fonts/truetype/dejavu/DejaVuSerif-Italic.ttf') else fo
    D.rectangle([L,T,L+W,T+H],outline=(90,90,90),width=2)
    for v in range(-3,4):
        x=L+(v+3.2)/6.4*W; D.line([x,T+H,x,T+H+10],fill=(60,60,60),width=2); D.text((x,T+H+14),str(v).replace('-','\u2212'),font=fo,fill=(40,40,40),anchor='ma')
    for h in (-1,-.5,0):
        y=T+(.12-h)/1.32*H; D.line([L-10,y,L,y],fill=(60,60,60),width=2); D.text((L-14,y),('%g'%h).replace('-','\u2212'),font=fo,fill=(40,40,40),anchor='rm')
    D.text((L+W/2,T-14),titre,font=fo,fill=(20,20,20),anchor='ms'); D.text((L+W-26,T+H-16),'v',font=fi,fill=(20,20,20),anchor='rb'); D.text((L+20,T+10),'h',font=fi,fill=(20,20,20),anchor='la'); return P
a=cadre(A,'hits in the future before an electron leaves'); b=cadre(B,'hits in the future and in the past'); P=Image.new('RGB',(a.width+b.width+20,a.height),'white'); P.paste(a,(0,0)); P.paste(b,(a.width+20,0)); P=P.resize((P.width*5//9,P.height*5//9),Image.LANCZOS); P.save(sys.argv[2],optimize=True)
