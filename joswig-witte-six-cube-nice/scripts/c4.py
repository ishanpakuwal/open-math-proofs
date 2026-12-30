import re,itertools,numpy as np
src=open('trop.py').read()
c4=r"""
1+s^2x_1x_3+s^8x_2x_3+s^{19}x_1x_2x_4
x_1+s^8x_1x_2x_3+s^{19}x_2x_4
x_2+s^{10}x_3x_4+s^{11}x_1x_4
x_3+s^4x_1x_2+s^{19}x_1x_3x_4+s^{24}x_2x_3x_4
x_4+s^{31}x_1x_2x_3x_4
"""
# positive control: x1 - 1 style needs sign; use x_1 + s x_2, x_2 + s x_1 ... has solution x=0 (Z pattern) -> feasible
head=src.split('src=r"""')[0]; tail=src.split('"""',2)[2]
for name,S,n in [("C4",c4,4),("control",r"""
1+s^2x_1x_2+s^3x_1
x_2+s^1x_1
""",2)]:
    code=head+'src=r"""'+S+'"""'+tail
    code=code.replace('repeat=6','repeat=%d'%n).replace('range(6)','range(%d)'%n).replace('[0]*6','[0]*%d'%n).replace('[(None,None)]*6','[(None,None)]*%d'%n).replace("re.findall(r'x_(\\d)',t): v[int(k)-1]+=1","re.findall(r'x_(\\d)',t): v[int(k)-1]+=1")
    code=code.replace('np.zeros(6)','np.zeros(%d)'%n).replace('range(7)','range(len(polys))')
    print(name); exec(code,{})
