# Recount the Hinrichs–Wenzel set B_n^sigma for the counterexample (plain Python).
sigma5 = [0, 27, 26, 1, 21, 6, 29, 4, 7, 30, 5, 17, 31, 11, 16, 3, 10, 25, 2, 22,
          24, 12, 23, 14, 13, 20, 15, 28, 8, 19, 18, 9]

def B(n, s):
    N = 2 ** n
    return [(k, l) for k in range(N) for l in range(N) if k + l < N and s(k) ^ s(l) == s(k + l)]

def tau(m):
    """sigma5 on the low 5 bits, identity on the m higher bits"""
    return lambda x: sigma5[x % 32] + 32 * (x // 32)

assert sorted(sigma5) == list(range(32))
print("identity, n=5:", len(B(5, lambda x: x)), "= 3^5 =", 3 ** 5)
for m in range(0, 4):
    n = m + 5
    c = len(B(n, tau(m)))
    print(f"n={n}: #B = {c}, 249*3^{m} = {249 * 3 ** m}, 3^n = {3 ** n}")
# the companion quantity #A_n^sigma (additive quadruples) for sigma5, against 6^5
N = 32
A = sum(1 for k in range(N) for l in range(N) for m in range(N)
        if 0 <= k + l - m < N and sigma5[k] ^ sigma5[l] ^ sigma5[m] == sigma5[k + l - m])
print("n=5: #A =", A, " 6^5 =", 6 ** 5)
