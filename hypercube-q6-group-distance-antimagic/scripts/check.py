# Independent check of the Z_2^6-distance antimagic labelling of Q6 (vertices = 6-bit integers, group = xor).
l=[49,40,37,57,13,2,30,60,1,54,56,39,28,29,34,58,4,6,42,15,35,0,59,33,21,53,44,55,17,62,46,47,10,43,24,50,7,18,26,22,11,38,3,63,20,27,61,41,19,31,5,51,16,9,45,8,14,32,36,48,23,12,52,25]
assert sorted(l)==list(range(64))
w=[0]*64
for x in range(64):
    for i in range(6): w[x]^=l[x^(1<<i)]
assert sorted(w)==list(range(64)); print("ok: labels and weights are both permutations of Z_2^6")
