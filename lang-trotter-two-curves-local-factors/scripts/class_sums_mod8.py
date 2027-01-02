def q8N(E):
    if E%2==1: return 6 if E==1 else 4 if E==5 else 3
    return 3
def tot(c,w):
    s=0
    for A in range(8):
        for B in range(8):
            for C in range(8):
                E=(A*A+B*C)%8
                if c(E): s+=q8N((E-w)%8)
                if not c((E+w)%8): s+=q8N((E+w)%8)
    return s
print([tot(lambda E:E%2==0,w) for w in (1,3,5,7)])
print([tot(lambda E:E%4!=2,w) for w in (2,6)])
print([sum(q8N(E)*q8N((E-w)%8) for E in range(8) if E%4) for w in (0,4)])
# alpha=1 top: sum_ABC [E even] q8N(E - d8), d8 in {1,5}
print([sum(q8N((((A*A+B*C)%8)-d)%8) for A in range(8) for B in range(8) for C in range(8) if (A*A+B*C)%2==0) for d in (1,5)])
