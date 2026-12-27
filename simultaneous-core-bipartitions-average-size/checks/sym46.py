import sympy as sp
s,a,b,t,T=sp.symbols('s a b t T',integer=True)
d=b-a
def EW(t,A): return t*A/s
def CovW(t,T,A): # t<=T
    return A*(s-A)*t*(s-T)/(s**2*(s-1))
# q_t = t d + s(W_t - Z_t);  r_t = q_t + s w_t, w_t = W_{t+1}-W_t
# use generic formulas: E[X_t X_T] = Cov + EX_t EX_T
def Eq(t): return t*d + s*(EW(t,a)-EW(t,b))
def Covq(t,T): # t<=T
    return s**2*(CovW(t,T,a)+CovW(t,T,b))
# Sum_t E q_t^2 and E (sum_t q_t)^2
Sq2 = sp.summation(Covq(t,t)+Eq(t)**2,(t,0,s-1))
# E(sum q)^2 = sum_{t,T} Cov + (sum E)^2 ; sum_{t,T}Cov = sum_t Cov(t,t) + 2 sum_{t<T} Cov(t,T)
covsum = sp.summation(Covq(t,t),(t,0,s-1)) + 2*sp.summation(sp.summation(Covq(t,T),(T,t+1,s-1)),(t,0,s-1))
Esumq2 = covsum + sp.summation(Eq(t),(t,0,s-1))**2
ES_q = sp.simplify(Sq2 - Esumq2/s)
# r_t = q_t + s w_t = t d + s(W_{t+1} - Z_t)
def Er(t): return t*d + s*(EW(t+1,a)-EW(t,b))
def Covr(t,T): # t<=T : Cov(W_{t+1},W_{T+1}) + Cov(Z_t,Z_T)
    return s**2*(CovW(t+1,T+1,a)+CovW(t,T,b))
Sr2 = sp.summation(Covr(t,t)+Er(t)**2,(t,0,s-1))
covsr = sp.summation(Covr(t,t),(t,0,s-1)) + 2*sp.summation(sp.summation(Covr(t,T),(T,t+1,s-1)),(t,0,s-1))
Esumr2 = covsr + sp.summation(Er(t),(t,0,s-1))**2
ES_r = sp.simplify(Sr2 - Esumr2/s)
total = sp.simplify((ES_q+ES_r - s*(s**2-1)/6)/(2*s))
pred = (s+1)*(a*(s-a)+b*(s-b)+1-s)/12
print(sp.factor(total)); print(sp.simplify(total-pred))
print('ES_q =',sp.factor(ES_q)); print('ES_r =',sp.factor(ES_r))
