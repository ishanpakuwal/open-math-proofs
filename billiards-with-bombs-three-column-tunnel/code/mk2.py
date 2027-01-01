import sys,subprocess,os
p,T,a,b,x0,y0,w,h,r0,o1,o2,o3,o4,col,sg,N=sys.argv[1:17]
out=subprocess.run(['/tmp/w/bomb/ck',p,T,x0,y0,w,h,N],capture_output=True,text=True,check=True).stdout.split('\n')
cks=[l.split() for l in out if l.strip()]
d='../lean/BB/Q%s'%p; os.makedirs(d,exist_ok=True)
def lit(c):
    t,x,y,dx,dy,ph,hx=c
    return '⟨%s, %s, %s, %s, %s, %s⟩'%(x if int(x)>=0 else '(%s)'%x, y if int(y)>=0 else '(%s)'%y, 'true' if dx=='1' else 'false','true' if dy=='1' else 'false',ph,hx if hx!='0x' else '0')
# file 0: box and k0
open(d+'/C0.lean','w').write('import BB.Generic\nnamespace BB.Q%s\nopen BB\ndef B : Box := ⟨%s, %s, %s, %s⟩\ndef k0 : CSt := ⟨0, 0, true, true, %s, 0⟩\nend BB.Q%s\n'%(p,x0,y0,w,h,p,p))
for i in range(1,len(cks)):
    n=int(cks[i][0])-int(cks[i-1][0])
    open(d+'/C%d.lean'%i,'w').write('import BB.Q%s.C%d\nnamespace BB.Q%s\nopen BB\ndef k%d : CSt := %s\nset_option maxRecDepth 100000 in\ntheorem s%d : crun B %d k%d = some k%d := by decide +kernel\nend BB.Q%s\n'%(p,i-1,p,i,lit(cks[i]),i,n,i-1,i,p))
last=len(cks)-1
expr='s1'
for i in range(2,len(cks)): expr='crun_trans (%s) s%d'%(expr,i)
open(d+'/Main.lean','w').write('''import BB.Q%s.C%d
namespace BB.Q%s
open BB
set_option maxRecDepth 100000 in
theorem reach : crun B %s ⟨0, 0, true, true, %s, 0⟩ = some k%d := by
  have h := %s
  exact h
set_option maxRecDepth 100000 in
theorem tail : checkTail B k%d (%s) (%s) %s %s %s %s %s (%s) (%s) = true := by decide +kernel
theorem tunnel : Tunnel %s %s (%s) (%s) %s %s %s %s (%s) (%s) :=
  tunnel_of_check (checkGen_of (by norm_num) reach tail) (by norm_num)
end BB.Q%s
'''%(p,last,p,T,p,last,expr,last,a,b,r0,o1,o2,o3,o4,col,sg,p,T,a,b,o1,o2,o3,o4,col,sg,p))
print(p,last)
