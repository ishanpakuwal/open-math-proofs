import sys,subprocess
# mk.py p T a b x0 y0 w h r0 o1 o2 o3 o4 col sg N
p,T,a,b,x0,y0,w,h,r0,o1,o2,o3,o4,col,sg,N=sys.argv[1:17]
out=subprocess.run(['/tmp/w/bomb/ck',p,T,x0,y0,w,h,N],capture_output=True,text=True,check=True).stdout.split('\n')
cks=[l.split() for l in out if l.strip()]
L=[]
L.append('import BB.Generic\nnamespace BB.R%s\nopen BB\n'%p)
L.append('def B : Box := ⟨%s, %s, %s, %s⟩\n'%(x0,y0,w,h))
def lit(c):
    t,x,y,dx,dy,ph,hx=c
    return '⟨%s, %s, %s, %s, %s, %s⟩'%(x if int(x)>=0 else '(%s)'%x, y if int(y)>=0 else '(%s)'%y, 'true' if dx=='1' else 'false','true' if dy=='1' else 'false',ph,hx if hx!='0x' else '0')
for i,c in enumerate(cks):
    L.append('def k%d : CSt := %s\n'%(i,lit(c)))
L.append('theorem k0_eq : k0 = ⟨0, 0, true, true, %s, 0⟩ := by decide\n'%p)
for i in range(1,len(cks)):
    n=int(cks[i][0])-int(cks[i-1][0])
    L.append('set_option maxRecDepth 100000 in\ntheorem s%d : crun B %d k%d = some k%d := by decide +kernel\n'%(i,n,i-1,i))
# chain
expr='s1'
for i in range(2,len(cks)): expr='crun_trans (%s) s%d'%(expr,i)
last=len(cks)-1
L.append('set_option maxRecDepth 100000 in\ntheorem reach : crun B %s ⟨0, 0, true, true, %s, 0⟩ = some k%d := by\n  have h := %s\n  rw [k0_eq] at h; exact h\n'%(T,p,last,expr))
L.append('set_option maxRecDepth 100000 in\ntheorem tail : checkTail B k%d (%s) (%s) %s %s %s %s %s (%s) (%s) = true := by decide +kernel\n'%(last,a,b,r0,o1,o2,o3,o4,col,sg))
L.append('theorem tunnel : Tunnel %s %s (%s) (%s) %s %s %s %s (%s) (%s) :=\n  tunnel_of_check (checkGen_of (by norm_num) reach tail) (by norm_num)\nend BB.R%s\n'%(p,T,a,b,o1,o2,o3,o4,col,sg,p))
open('../lean/BB/R%s.lean'%p,'w').write(''.join(L))
print(len(cks))
