from sympy.combinatorics import Permutation, PermutationGroup
# D8 on {0,1,2,3}: r=(0 1 2 3), s=(1 3); second copy on {4..7}; swap
r1=Permutation([[0,1,2,3]],size=8); s1=Permutation([[1,3]],size=8)
r2=Permutation([[4,5,6,7]],size=8); s2=Permutation([[5,7]],size=8)
t=Permutation([[0,4],[1,5],[2,6],[3,7]],size=8)
H=PermutationGroup([r1,s1,r2,s2,t]); D=H.derived_subgroup()
print(H.order(), D.order(), D.is_abelian)
els=list(D.generate())
from collections import Counter
print("element orders",Counter(e.order() for e in els))
print("center order",D.center().order(), "derived of D",D.derived_subgroup().order())
# D8 x C2: orders: 1:1, 2:11, 4:4 ; center order 4; derived order 2
