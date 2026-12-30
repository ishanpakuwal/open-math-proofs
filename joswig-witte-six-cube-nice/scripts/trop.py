import re, itertools, numpy as np
from scipy.optimize import linprog
src=r"""
1+s^2x_5x_6+s^8x_1x_6+s^{55}x_1x_3+s^{57}x_1x_3x_5x_6+s^{124}x_2x_3+s^{151}x_2x_3x_5x_6+s^{157}x_1x_2x_3x_6+s^{197}x_1x_2x_4+s^{218}x_2x_4x_6+s^{224}x_1x_2x_4x_5x_6
x_6+s^4x_1x_5+s^{41}x_2x_5x_6+s^{55}x_1x_3x_6+s^{122}x_1x_4x_5x_6+s^{128}x_1x_2x_3x_5+s^{149}x_2x_3x_6+s^{167}x_3x_4x_5x_6+s^{189}x_2x_4x_5+s^{222}x_1x_2x_4x_6
x_5+s^8x_1x_5x_6+s^{55}x_1x_3x_5+s^{124}x_2x_3x_5+s^{157}x_1x_2x_3x_5x_6+s^{197}x_1x_2x_4x_5+s^{218}x_2x_4x_5x_6
x_1+s^8x_2x_5+s^{35}x_3x_6+s^{55}x_4x_5x_6+s^{89}x_1x_4x_5+s^{92}x_1x_2x_6+s^{124}x_1x_2x_3+s^{134}x_3x_4x_5+s^{185}x_2x_4+s^{218}x_1x_3x_4x_6+s^{311}x_2x_3x_4x_6+s^{380}x_1x_2x_3x_4x_5x_6
x_2+s^{10}x_3x_5+s^{39}x_4x_6+s^{67}x_1x_2x_5+s^{81}x_1x_4+s^{126}x_3x_4+s^{193}x_1x_3x_4x_5+s^{286}x_2x_3x_4x_5+s^{364}x_1x_2x_3x_4x_6
x_3+s^{12}x_4x_5+s^{37}x_2x_6+s^{57}x_1x_2+s^{118}x_1x_4x_6+s^{163}x_3x_4x_6+s^{183}x_1x_3x_4+s^{276}x_2x_3x_4+s^{337}x_1x_2x_3x_4x_5
x_4+s^{49}x_3x_5x_6+s^{106}x_1x_2x_5x_6+s^{325}x_1x_2x_3x_4+s^{325}x_2x_3x_4x_5x_6+s^{232}x_1x_3x_4x_5x_6
"""
polys=[]
for line in src.strip().splitlines():
    terms=[]
    for t in line.split('+'):
        m=re.match(r's\^\{?(\d+)\}?',t); e=int(m.group(1)) if m else 0
        v=[0]*6
        for k in re.findall(r'x_(\d)',t): v[int(k)-1]+=1
        terms.append((e,tuple(v)))
    polys.append(terms)
def feasible(sel,live):
    # sel: list of (j, p, q); constraints val_p=val_q<=val_t for t live in j
    A_eq=[];b_eq=[];A_ub=[];b_ub=[]
    for j,p,q in sel:
        ep,mp=p; eq,mq=q
        A_eq.append(np.array(mp)-np.array(mq)); b_eq.append(eq-ep)
        for (et,mt) in live[j]:
            A_ub.append(np.array(mp)-np.array(mt)); b_ub.append(et-ep)
    r=linprog(np.zeros(6),A_ub=A_ub or None,b_ub=b_ub or None,A_eq=A_eq or None,b_eq=b_eq or None,bounds=[(None,None)]*6,method='highs')
    return r.status==0
count=0; sols=[]
for Z in itertools.product([0,1],repeat=6):  # 1 = coordinate identically zero
    for eps in itertools.product([1,-1],repeat=6):
        if any(Z[i] and eps[i]==-1 for i in range(6)): continue
        live=[];ok=True;choices=[]
        for j,P in enumerate(polys):
            L=[(e,m) for e,m in P if all(not(Z[i] and m[i]) for i in range(6))]
            live.append(L)
            if not L: choices.append(None); continue
            sg=lambda m: np.prod([eps[i]**m[i] for i in range(6)])
            pos=[t for t in L if sg(t[1])>0]; neg=[t for t in L if sg(t[1])<0]
            if not pos or not neg: ok=False;break
            choices.append([(p,q) for p in pos for q in neg])
        if not ok: continue
        order=[j for j in range(7) if choices[j] is not None]
        order.sort(key=lambda j:len(choices[j]))
        def dfs(k,sel):
            global count
            count+=1
            if not feasible(sel,live): return None
            if k==len(order): return list(sel)
            j=order[k]
            for p,q in choices[j]:
                r=dfs(k+1,sel+[(j,p,q)])
                if r: return r
            return None
        r=dfs(0,[])
        if r: sols.append((Z,eps,r)); print("FEASIBLE",Z,eps,r,flush=True)
print("LP calls",count,"feasible patterns",len(sols))
