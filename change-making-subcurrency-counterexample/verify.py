# Independent check: the currency C_a = (1,2,a,a+1,2a,2a+1,3a,4a) is orderly (greedy optimal
# for every amount up to a bound well past the Kozen-Zaks bound a_{k-1}+a_k = 7a), while the
# sub-currency (1,2,a,2a+1) is not, for a >= 6.
def bad_amounts(A, N):
    A = sorted(A); INF = 10**9; opt = [0] + [INF]*N
    for c in range(1, N+1):
        opt[c] = min(opt[c-x] + 1 for x in A if x <= c)
    out = []
    for c in range(1, N+1):
        g, r = 0, c
        for x in reversed(A): g += r // x; r %= x
        if g != opt[c]: out.append((c, g, opt[c]))
    return out
for a in range(3, 61):
    C = [1, 2, a, a+1, 2*a, 2*a+1, 3*a, 4*a]
    assert bad_amounts(C, 20*a) == [], a
    sub = bad_amounts([1, 2, a, 2*a+1], 8*a)
    assert (sub != []) == (a >= 6), a
    if a >= 6: assert sub[0][0] == 3*a and sub[0][2] == 3
    # closed form for greedy: ceil((q+2s)/4) with x = q a + s
    for x in range(1, 20*a):
        g, r = 0, x
        for c in reversed(C): g += r // c; r %= c
        q, s = divmod(x, a)
        assert g == -(-(q + 2*s) // 4)
print("all checks passed for 3 <= a <= 60")
