"""Generic prover: for base p, outer variables O (digit words read LSB first),
one summed variable s, linear forms with integer coefficients, binomials of
form pairs reduced via Lucas, extra digit-flags, and a final weight.
Proves  sum_{s>=0} weight = 0  for ALL values of the outer variables by
computing the span of reachable weight vectors exactly."""
from fractions import Fraction
from itertools import product
class Prover:
    def __init__(s,p,outer,summed,forms,binoms,flags,weight,pad=3):
        s.p=p; s.outer=outer; s.summed=summed; s.forms=forms; s.binoms=binoms
        s.flags=flags; s.weight=weight; s.pad=pad
    def run(s):
        p=s.p; vars_=s.outer+[s.summed]
        init=(tuple(f.get('c',0) for f in s.forms), tuple(1 for _ in s.binoms),
              tuple(fl[0] for fl in s.flags))
        def lucas(a,b):
            from math import comb
            return comb(a,b)%p if b<=a else 0
        def step(st,od):
            carr,prods,fls=st; res=[]
            for sd in range(p):
                dig=dict(zip(s.outer,od)); dig[s.summed]=sd
                nc=[];digs=[]
                for f,c in zip(s.forms,carr):
                    t=sum(f.get(v,0)*dig[v] for v in vars_)+c
                    digs.append(t%p); nc.append(t//p)
                np_=tuple(pr*lucas(digs[a],digs[b])%p for pr,(a,b) in zip(prods,s.binoms))
                nf=tuple(fl[1](x,dig) for fl,x in zip(s.flags,fls))
                res.append((tuple(nc),np_,nf))
            return res
        alph=list(product(range(p),repeat=len(s.outer)))
        idx={init:0}; states=[init]; trans={}
        k=0
        while k<len(states):
            st=states[k]
            for od in alph:
                for t in step(st,od):
                    if t not in idx: idx[t]=len(states); states.append(t)
                    trans.setdefault((k,od),[]).append(idx[t])
            k+=1
        S=len(states)
        def vm(x,od):
            y={}
            for a,xa in x.items():
                for b in trans[(a,od)]: y[b]=y.get(b,0)+xa
            return {b:v for b,v in y.items() if v}
        def fin(st):
            carr,prods,fls=st
            if any(c not in (0,-1) for c in carr): return 0
            neg=tuple(c==-1 for c in carr)
            return s.weight(neg,prods,fls)
        f={n:fin(st) for n,st in enumerate(states)}
        zero=tuple(0 for _ in s.outer)
        def value(x):
            for _ in range(s.pad): x=vm(x,zero)
            return sum(v*f[b] for b,v in x.items())
        s.vm=vm; s.f=f; s.value=value; s.alph=alph; s.init={0:1}; s.S=S
        # reachable span
        basis={}  # pivot -> vector(dict of Fractions)
        queue=[{0:Fraction(1)}]; ok=True; dim=0
        while queue:
            v=queue.pop()
            v={a:Fraction(b) for a,b in v.items()}
            while True:   # reduce until no existing pivot occurs in v
                hit=[pv for pv in sorted(basis) if v.get(pv)]
                if not hit: break
                pv=hit[0]; bv=basis[pv]; c=v[pv]/bv[pv]
                for a,b in bv.items():
                    v[a]=v.get(a,0)-c*b
                v={a:b for a,b in v.items() if b}
            if not v: continue
            pv=min(v); basis[pv]=v; dim+=1
            if value(v)!=0: ok=False
            for od in alph: queue.append(vm(v,od))
        return ok,dim,S
    def eval(s,vals):
        """automaton value for concrete outer values (for sanity checks)"""
        p=s.p; x=s.init
        L=max(max(vals),1).bit_length()+2
        for t in range(L):
            od=tuple((v//p**t)%p for v in vals)
            x=s.vm(x,od)
        return s.value(x)
