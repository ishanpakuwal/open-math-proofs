# Checks Lemma A: for random partial quotients, W M_{K-1} M_K ... M_k (W a nonempty suffix of M_K)
# is a suffix of M_{k+1} M_k, hence a factor of the characteristic word.
import random
def Ms(a,n):
    M=['0','0'*(a[0]-1)+'1']
    for k in range(1,n): M.append(M[k]*a[k]+M[k-1])
    return M
bad=0
for trial in range(300):
    a=[random.randint(1,4) for _ in range(12)]
    M=Ms(a,11)
    for K in range(1,5):
        for wl in range(1,len(M[K])+1):
            W=M[K][-wl:]
            for k in range(K,9):
                z=W+''.join(M[K-1:k+1])
                if not (M[k+1]+M[k]).endswith(z): bad+=1
print('failures',bad)
