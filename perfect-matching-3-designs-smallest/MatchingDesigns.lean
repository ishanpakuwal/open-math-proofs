import Mathlib
open Finset
namespace MatchingDesigns

/-- A perfect matching on the points `0, ..., N-1`, given by its partner function: an involution
without fixed points. The edge `{a, b}` belongs to the matching iff `f a = b`. -/
def IsPM {N : ℕ} (f : Fin N → Fin N) : Prop := ∀ x, f (f x) = x ∧ f x ≠ x

instance {N : ℕ} (f : Fin N → Fin N) : Decidable (IsPM f) := by unfold IsPM; infer_instance

/-- The members of `D` that contain the three edges `ab`, `cd`, `eg`. -/
def containing {N : ℕ} (D : Finset (Fin N → Fin N)) (a b c d e g : Fin N) : Finset (Fin N → Fin N) :=
  D.filter fun f => f a = b ∧ f c = d ∧ f e = g

/-- `D` is an `(n-3,1,1,1)`-factorisation of index `k` on `N = 2n` points: a non-empty set of perfect
matchings such that any three pairwise disjoint edges lie in exactly `k` members. -/
structure IsFactorisation {N : ℕ} (D : Finset (Fin N → Fin N)) (k : ℕ) : Prop where
  nonempty : D.Nonempty
  pm : ∀ f ∈ D, IsPM f
  index : ∀ a b c d e g : Fin N, [a, b, c, d, e, g].Nodup → (containing D a b c d e g).card = k

/-- `D` is not the set of all perfect matchings. -/
def Nontrivial {N : ℕ} (D : Finset (Fin N → Fin N)) : Prop := ∃ f, IsPM f ∧ f ∉ D

/-! ### Counting on 12 points -/

abbrev V := Fin 12

def bit (B r : ℕ) : Bool := Nat.beq (B / 2 ^ r % 2) 1

/-- Position of a matching in the lexicographic list of all matchings. -/
def rk (f : V → V) : ℕ → List V → ℕ → ℕ
  | 0, _, r => r
  | _+1, [], r => r
  | n+1, x::xs, r =>
    let i := xs.findIdx (fun y => Nat.beq y.val (f x).val)
    rk f n (xs.eraseIdx i) (r * xs.length + i)

def cnt (b : ℕ → Bool) (p : V → V → Bool) : ℕ → List V → ℕ → ℕ
  | 0, _, r => bif b r then 1 else 0
  | _+1, [], r => bif b r then 1 else 0
  | n+1, x::xs, r => (xs.zipIdx.map fun yi =>
      bif p x yi.1 then cnt b p n (xs.eraseIdx yi.2) (r * xs.length + yi.2) else 0).sum

def okE (a b x y : V) : Bool :=
  (Nat.beq x.val a.val == Nat.beq y.val b.val) && (Nat.beq x.val b.val == Nat.beq y.val a.val)

def R : List V := [0,1,2,3,4,5,6,7,8,9,10,11]

def test (b : ℕ → Bool) (k : ℕ) : Bool :=
  let l : List V := [2,3,4,5,6,7,8,9,10,11]
  l.all fun c => l.all fun d => bif Nat.ble d c then true else
    l.all fun e => bif (Nat.ble e c || Nat.beq e d) then true else
     l.all fun g => bif (Nat.ble g e || Nat.beq g d) then true else
      Nat.beq (cnt b (fun x y => okE 0 1 x y && okE c d x y && okE e g x y) 6 R 0) k

def lk (acc : List (V × V)) (z : V) : V :=
  match acc with
  | [] => z
  | (u, v) :: t => bif Nat.beq z.val u.val then v else bif Nat.beq z.val v.val then u else lk t z

def chk (b : ℕ → Bool) (σ : V → V) : ℕ → List V → ℕ → List (V × V) → Bool
  | 0, _, r, acc => !(b r) || b (rk (lk acc) 6 R 0)
  | _+1, [], _, _ => false
  | n+1, x::xs, r, acc => xs.zipIdx.all fun yi =>
      chk b σ n (xs.eraseIdx yi.2) (r * xs.length + yi.2) ((σ x, σ yi.1) :: acc)

/-- `x ↦ x + 1` and `x ↦ 2 x` modulo 11, fixing the point 11. -/
def σ₁ : V → V := ![1,2,3,4,5,6,7,8,9,10,0,11]
def σ₂ : V → V := ![0,2,4,6,8,10,1,3,5,7,9,11]

def B6 : ℕ := 0x651107d0e2891c2c4a3d08a09ba82a9523ab1181a4d4505e25528728b1460c6306e8d44591a2c896618257222aa68ae2491329950c95264c5342888e8ccac54264c894cc5454d44722a8d0a24d8d1451394395541c328ad1051707c15741b81203b1a0e88d8a82e859580da684447668c2a542362a472c21d4314f1011ea88ac5986a1416957444a34351281b5e0942a383546c4503acd42352954840b99e1841e5510dc428571542d6a21950a919454b58198f0089d5582a60e945287484d53150cc4d13251e0748510f4661462b5460c71026e8275b207382454a11b8889d6292a8c3710519a233620b9d80ba835064463a44b14b0515c592a5305455039c99455155160c17206788aa4f2361451c41714ca47150c70c67210a8cc25c46367090638a29932953a12c32a310b2c64e0a4d240f348321d4aac0a29878cc44aa388d8644aa548c1ca7422b4892ab1a1c028bc3a4ca825a450b947842c268e46862b868229cb2c29c80a8e609d1d0aa28a82baa88722b130c46a11ad8e10535615888c69e08cc2ca2c4aa2263955096853079938152a409bec80163a039991c8995c886a893511c70231b2c0b23a181aa2e14c551591690713455861295e01d0e24c2753142a542b272312aa850e8584f45428555454666223310b3861c91caec008eaa4c20c7a1a3189c909c0d67d401534c8e0b192a431b2180f4a871271191cad0234aa23556053135828e3a221aab0e09e12465230731c44a3433a1591a3445a84e22a64a8ce1881cc6c2619a239858865c3a8149c20c789468ba1f22161281ea4d1251c30c3942d530c3a43109e60e384c3702213ea58430d4b4461a8a89ac626b4090ce1a50c5cc9a00f85807c2a5ab80a856e21198aa8a388d162903652953a188a29ea0c52a930e118ac39818ca2c361a1ac1c29331ca3448d10eab0492d08accb22318d51885a33a88aa42a1ca847049b4d4344a8a29b318911a54571940cd45522d188569601b39428c73431531184b854c4bc0a0e535259444b645505b12591c053921558554a4b11d4514c1236d604e41a364861d34280db6a44069d8b81c09988e82aaa931948e8344e842666a309709351474522a5302d3426ba203532c5490d4724631562642a2b50b20d515156588a1d11652a8c3711806c45e384688d4ae42c06e960470b898a195388512aa85c950e04e50e2bc445e8414a92c27151551554e04e1803cf30328e1645981549c519891939458998c0c56aa82a2c6526431c390b06ab07126328986ccc04a7646236239446aa2189c2a2654c51c2c455b0866c450792919a514748609d50553944cc324a91299289cae8175044558e18514d49a62256912453b0ac2aa10b1d8e04ac8984e2167521869558702b22636018f4c1c07c35147506434349695485a315892a29806d95261a8a58a86e20272aa2ac0ab55053195544a0ab8562a4303e1b12413970ac05a55d1128d0d44a06d78250a8f28883e871448e16251e84504dd4a60a8aa0739328aa2aa2c182e50575510e45626188d4235b1c24346313921381acfa802a6991c0c35151358c4d681219c34a18b90970a98978141ca6a4b28896c8d2c08e17131432a710a25550b92ea088ab1c30a29a934c44ad22694c151540e726515455458305d610ea18a78808f544562cc350a0b4aba2251a1a8940daf04a151c1aa362281d66a11a94aa4205ccf0c20f2a886e2142b8aa16b510ca8548ca2a5ac0cc78044eaac153074a2943a426a98a8662689928f03a42887a330a315aa306388137413ad9039c122a508dc444eb1495461b8828cd119b105cec0
def B7 : ℕ := 0x72649ac3cc622478d53a15c95d0ec5632509ec55675323a94271788762a7399186e55629638998d6546a26e335666451e546675321f28a2b8760ea51970d45c7562a09f13a978358d14ce51738370a5d47389414f89e5ac8671342ea9a52e71229b32555c99152dc4b1a8bc5659a849cd2875563991c4c55e91c25d4ae47c230bb82aab0abaaa8aee04b470a75aa1d42e39c2ae6238aaa65233de80d4ccd58ab82ac1b895ae9381d98726b5322b4561d4946ed861c664f42730ca3d4b15750bab22097b3982957a2987d43472a9268f61233a75498a75c33330c8e6305fab4318aae8c82f56871e81c4f8362b3c0dc6a632970e81cb66858eb271b0d0acd4c9d46835d8aaa5e41732236d11af1c8b6a135e0c1d9156ad52938cb1ab328b9468c4f524fa4c0a6da70b0f8a11eee84562a8d4dae83c2a331d2e0cd34b8f0352b549a46d34632e3950e6965302f55a3b4501dd51c551d4b1cabb04c8e263c51d752665c22a6bb9411ab46a3e4541d8fc26450f036edb1346c2f50a1aac89e5b46ac8d02e693a4372d15d330558f2198be8cd42d51a4792a5555386c35b49193c887b75211ad558a55c3621d55c50e3391686d7532253ae1949d14559e26673883474dc2953985e3f03278c20f654aa0bb8fc0e523cab1541cb1cc65a2b46ea4542f43a974a8b2c54b37505867275c1326a9b285cdb88613b15ccc6266e8aa1595e1391d2b28f325c1ca1c68ad75646364b81616e70b31ccacc54661e31e41f2caa968553a299d8b41c545ed4542758f1465e351294ba839764e0a4f1d4c8e278f2231a94baca47a84cde1147a526aad14f91542e52aa762923e6623255cc1d61ccb744c15d67083ae5c4a8738293e29cbaa1b8398f82295e4658bc5c078af12b8a4c566a369c4b534b5848e6518b98d56a70f245b30956a1a3b12cfa311d5407b8e85469e7c4235164db274574324b93e9048db20ee991aee071d0da1c41dd518e558a6e4c2e4caa5668c26e58aae2c5c6a6c528eb0e740e1581b7cc2b6e2162ac44ff448d616334acf008eeba49c8d555282eadc50da2c59936a876255551a95599501fbd0360ab865c147f522e6a873310bd3017e6612ad52e14a4eb552c92b5546782c7384738d88e60eb95268578ae0ba2d067c15c6da0f48ae8cc0e71ca94cad34a2f13a4d0d45bcc428baa672d24a5a56a275d8329c496635a89c5aca360e905dc5a8f2351f81c8671570972e523a8ad15c7055da4c6b2436a6d0e289b89e4c3a8dc2cae1d5245d162a76ae03d2345590b6ce075731c9900dbf5058732e740a2e91b63156ae62e0aab4528f5a29a6299d8ac43aca8cf94413e2ea334a678191b65aa5d2611a99a95605e54d75646433361aab8529d1b858cb509da5655c0b83e56a2ac9c1f22149f1789a9a3661742a9725954fa24aaa4aaa828f956a8e7181ce4b3646a8ae313cb57001b73b15ab2213b0a4ff449259b56442aeaaa2bb812d1c29d6a8750bb9324d61e631123c6a9d0ae4ae8e361a159a993a8d06bb1554bc88a1e06ddb6268d85ea14355913a966ea0b0ce4eb8264d53650b9983ac3996e8982bace1075cb8951d61ce81c2b036f9856dc42c55798851754ce5a494b4ad44ebb04f03236cb54ba4c2353352ac0bdc6c342b3532751a0d762aa979062af48e12ea5723e1185dc1555855d554577025a3853ad50ea171ce157311c55532919ef406a666ac55c1560dc4ad749c0ecc3935a9915a2b0ea4a376c30e3327a1398651ea58aba85d59104bd9cc14abd14c3ea1a39549347b0919d3aa4c53ae199986473182fd5a18c55746417ab438f40e27c1b15

/-! ### Correctness of the counting function -/

open Classical in
/-- Matchings of the points of `rem`, extended by the identity. -/
noncomputable def A (rem : List V) : Finset (V → V) := univ.filter fun g =>
  (∀ x ∈ rem, g x ∈ rem ∧ g (g x) = x ∧ g x ≠ x) ∧ ∀ x, x ∉ rem → g x = x

lemma sum_zipIdx (xs : List V) (F : V × ℕ → ℕ) :
    (xs.zipIdx.map F).sum = ∑ i : Fin xs.length, F (xs[i], i.1) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

lemma findIdx_eq {xs : List V} (hn : xs.Nodup) (i : ℕ) (hi : i < xs.length) {y : V} (hy : y = xs[i]) :
    xs.findIdx (fun z => Nat.beq z.val y.val) = i := by
  subst hy
  rw [List.findIdx_eq hi]
  refine ⟨by simp, fun j hj => ?_⟩
  have : xs[j] ≠ xs[i] := fun h => by
    have := (hn.getElem_inj_iff).mp h; omega
  have h2 : xs[j].val ≠ xs[i].val := fun h => this (Fin.ext h)
  rw [Bool.eq_false_iff]
  intro h; exact h2 (Nat.beq_eq.mp h)

lemma mem_eraseIdx' {xs : List V} (hn : xs.Nodup) (i : ℕ) (hi : i < xs.length) (z : V) :
    z ∈ xs.eraseIdx i ↔ z ∈ xs ∧ z ≠ xs[i] := by
  rw [← hn.erase_getElem i hi, hn.mem_erase_iff]; tauto

lemma rk_congr {g h : V → V} : ∀ (n : ℕ) (rem : List V) (r : ℕ), (∀ x ∈ rem, g x = h x) →
    rk g n rem r = rk h n rem r
  | 0, _, _, _ => rfl
  | _+1, [], _, _ => rfl
  | n+1, x::xs, r, H => by
    simp only [rk]
    rw [H x (by simp)]
    exact rk_congr n _ _ fun z hz => H z (by simp [List.mem_of_mem_eraseIdx hz])

lemma rk_step {g : V → V} {n : ℕ} {x : V} {xs : List V} {r : ℕ} (hn : xs.Nodup) (i : ℕ)
    (hi : i < xs.length) (h : g x = xs[i]) :
    rk g (n+1) (x::xs) r = rk g n (xs.eraseIdx i) (r * xs.length + i) := by
  simp only [rk]; rw [findIdx_eq hn i hi h]

lemma cnt_eq (b : ℕ → Bool) (p : V → V → Bool) (hp : ∀ x y, p x y = p y x) :
    ∀ (n : ℕ) (rem : List V) (r : ℕ), rem.Nodup → rem.length = 2 * n →
    cnt b p n rem r = ((A rem).filter fun g => (∀ x ∈ rem, p x (g x) = true) ∧ b (rk g n rem r) = true).card := by
  intro n
  induction n with
  | zero =>
    intro rem r _ hl
    obtain rfl : rem = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    have : A [] = {id} := by
      ext g; simp only [A, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; funext x; exact h.2 x (by simp)
      · rintro rfl; simp
    rw [this, filter_singleton]
    simp only [cnt, rk]
    by_cases hb : b r = true <;> simp [hb]
  | succ n ih =>
    intro rem r hnd hl
    match rem, hl with
    | [], hl => simp at hl
    | x::xs, hl =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hlen : xs.length = 2 * n + 1 := by simp at hl; omega
    simp only [cnt]
    rw [sum_zipIdx]
    set S := (A (x::xs)).filter fun g => (∀ z ∈ x::xs, p z (g z) = true) ∧ b (rk g (n+1) (x::xs) r) = true with hS
    have hmaps : ∀ g ∈ S, g x ∈ xs := by
      intro g hg
      simp only [hS, mem_filter, A, mem_univ, true_and] at hg
      have h1 := hg.1.1 x (by simp)
      rcases List.mem_cons.mp h1.1 with h | h
      · exact absurd h h1.2.2
      · exact h
    have hpart : S.card = ∑ i : Fin xs.length, (S.filter fun g => g x = xs[i]).card := by
      rw [← card_biUnion]
      · congr 1; ext g
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · intro hg
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hmaps g hg)
          exact ⟨⟨i, hi⟩, hg, he.symm⟩
        · rintro ⟨_, h, _⟩; exact h
      · intro i _ j _ hij
        rw [Function.onFun, disjoint_left]
        intro g h1 h2
        have h3 := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
        exact hij (Fin.ext (hxs.getElem_inj_iff.mp h3))
    rw [hpart]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨i, hi⟩ := i
    simp only [Fin.getElem_fin]
    set y := xs[i] with hy
    have hyx : y ≠ x := fun h => hx (h ▸ List.getElem_mem hi)
    have hym : y ∈ xs := List.getElem_mem hi
    have hm := mem_eraseIdx' hxs i hi
    rw [← hy] at hm
    have hnx : x ∉ xs.eraseIdx i := fun h => hx ((hm x).mp h).1
    have hny : y ∉ xs.eraseIdx i := fun h => ((hm y).mp h).2 rfl
    cases hpx : p x y with
    | false =>
      symm
      simp only [cond_false, card_eq_zero, filter_eq_empty_iff]
      intro g hg h
      have := (mem_filter.mp hg).2.1 x (by simp)
      rw [h, hpx] at this; exact absurd this (by simp)
    | true =>
      simp only [cond_true]
      rw [ih _ _ (hxs.eraseIdx i) (by rw [List.length_eraseIdx_of_lt hi]; omega)]
      refine card_nbij' (fun g' z => if z = x then y else if z = y then x else g' z)
        (fun g z => if z = x ∨ z = y then z else g z) ?_ ?_ ?_ ?_
      · intro g' hg'
        simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg'
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg'
        have hne : ∀ z ∈ xs.eraseIdx i, z ≠ x ∧ z ≠ y := fun z hz =>
          ⟨fun h => hnx (h ▸ hz), fun h => hny (h ▸ hz)⟩
        simp only [hS, A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, if_true, and_true]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro z hz
          by_cases zx : z = x
          · subst zx; simp [hyx, hym]
          by_cases zy : z = y
          · subst zy; simp [hyx, hyx.symm]
          have hz' : z ∈ xs.eraseIdx i := (hm z).mpr ⟨(List.mem_cons.mp hz).resolve_left zx, zy⟩
          have h5 := h1 z hz'
          have h6 := hne _ h5.1
          simp only [zx, zy, if_false, h6.1, h6.2]
          exact ⟨List.mem_cons_of_mem _ ((hm _).mp h5.1).1, h5.2⟩
        · intro z hz
          have zx : z ≠ x := fun h => hz (by simp [h])
          have zy : z ≠ y := fun h => hz (by simp [h, hym])
          simp only [zx, zy, if_false]
          exact h2 z fun h => hz (List.mem_cons_of_mem _ ((hm z).mp h).1)
        · intro z hz
          by_cases zx : z = x
          · subst zx; simp [hpx]
          by_cases zy : z = y
          · subst zy; simp [hyx]; rw [hp]; exact hpx
          simp only [zx, zy, if_false]
          exact h3 z ((hm z).mpr ⟨(List.mem_cons.mp hz).resolve_left zx, zy⟩)
        · rw [rk_step hxs i hi (by simp [hy]), rk_congr (h := g')]
          · exact h4
          · intro z hz; simp [hne z hz]
      · intro g hg
        simp only [hS, A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hg
        have h6 : g y = x := by rw [← h5]; exact (h1 x (by simp)).2.1
        have hne : ∀ z ∈ xs.eraseIdx i, z ≠ x ∧ z ≠ y := fun z hz =>
          ⟨fun h => hnx (h ▸ hz), fun h => hny (h ▸ hz)⟩
        have hin : ∀ z ∈ xs.eraseIdx i, z ∈ x::xs := fun z hz =>
          List.mem_cons_of_mem _ ((hm z).mp hz).1
        have hg1 : ∀ z ∈ xs.eraseIdx i, g z ≠ x ∧ g z ≠ y := by
          intro z hz
          constructor
          · intro h
            have := (h1 z (hin z hz)).2.1
            rw [h, h5] at this; exact (hne z hz).2 this.symm
          · intro h
            have := (h1 z (hin z hz)).2.1
            rw [h, h6] at this; exact (hne z hz).1 this.symm
        simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro z hz
          have h7 := h1 z (hin z hz)
          simp only [hne z hz, hg1 z hz, or_self, if_false]
          exact ⟨(hm _).mpr ⟨(List.mem_cons.mp h7.1).resolve_left (hg1 z hz).1, (hg1 z hz).2⟩, h7.2⟩
        · intro z hz
          by_cases h : z = x ∨ z = y
          · simp [h]
          · simp only [h, if_false]
            push Not at h
            refine h2 z fun h7 => hz ((hm z).mpr ⟨(List.mem_cons.mp h7).resolve_left h.1, h.2⟩)
        · intro z hz
          simp only [hne z hz, or_self, if_false]; exact h3 z (hin z hz)
        · rw [rk_step hxs i hi h5] at h4
          rw [rk_congr (h := g)]
          · exact h4
          · intro z hz; simp [hne z hz]
      · intro g' hg'
        simp only [A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg'
        funext z
        by_cases h : z = x ∨ z = y
        · simp only [h, if_true]
          exact (hg'.1.2 z (by rcases h with rfl | rfl <;> assumption)).symm
        · push Not at h; simp [h]
      · intro g hg
        simp only [hS, A, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
        have h6 : g y = x := by rw [← hg.2]; exact (hg.1.1.1 x (by simp)).2.1
        funext z
        by_cases zx : z = x
        · subst zx; simp only [if_true]; exact hg.2.symm
        by_cases zy : z = y
        · subst zy; simp [h6, hyx]
        simp [zx, zy]

lemma R_nodup : R.Nodup := by decide
lemma R_len : R.length = 2 * 6 := rfl
lemma mem_R (x : V) : x ∈ R := by revert x; decide

attribute [local irreducible] R

/-- The set of perfect matchings whose position is selected by `b`. -/
def D (b : ℕ → Bool) : Finset (V → V) := univ.filter fun f => IsPM f ∧ b (rk f 6 R 0) = true

lemma okE_symm (a b x y : V) : okE a b x y = okE a b y x := by
  simp only [okE]
  cases Nat.beq x.val a.val <;> cases Nat.beq y.val b.val <;> cases Nat.beq x.val b.val <;>
    cases Nat.beq y.val a.val <;> rfl

lemma okE_iff {f : V → V} (hf : IsPM f) (a b : V) : (∀ x, okE a b x (f x) = true) ↔ f a = b := by
  have key : ∀ x y, okE a b x y = true ↔ ((x = a ↔ y = b) ∧ (x = b ↔ y = a)) := by
    intro x y
    have e : ∀ u v u' v' : V, (Nat.beq u.val v.val == Nat.beq u'.val v'.val) = true ↔ (u = v ↔ u' = v') := by
      intro u v u' v'
      rw [beq_iff_eq, Bool.eq_iff_iff, Fin.ext_iff, Fin.ext_iff]
      exact iff_congr (Iff.of_eq Nat.beq_eq) (Iff.of_eq Nat.beq_eq)
    rw [okE, Bool.and_eq_true, e, e]
  simp only [key]
  constructor
  · intro h; exact (h a).1.mp rfl
  · rintro rfl x
    refine ⟨⟨fun h => by rw [h], fun h => ?_⟩, ⟨fun h => by rw [h, (hf a).1], fun h => ?_⟩⟩
    · rw [← (hf x).1, h, (hf a).1]
    · rw [← (hf x).1, h]

lemma card_containing (b : ℕ → Bool) (a a' c d e g : V) :
    (containing (D b) a a' c d e g).card
      = cnt b (fun x y => okE a a' x y && okE c d x y && okE e g x y) 6 R 0 := by
  rw [cnt_eq b _ ?_ 6 R 0 R_nodup R_len]
  · refine congrArg Finset.card (Finset.ext fun f => ?_)
    simp only [containing, D, A, mem_filter, mem_univ, true_and, mem_R, forall_true_left, not_true,
      false_imp_iff, implies_true, and_true, Bool.and_eq_true, forall_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨fun x => (h1 x).1, fun x => (h1 x).2⟩, ⟨⟨(okE_iff h1 _ _).mpr h3, (okE_iff h1 _ _).mpr h4⟩, (okE_iff h1 _ _).mpr h5⟩, h2⟩
    · rintro ⟨⟨h1, h1'⟩, ⟨⟨h3, h4⟩, h5⟩, h2⟩
      have h : IsPM f := fun x => ⟨h1 x, h1' x⟩
      exact ⟨⟨h, h2⟩, (okE_iff h _ _).mp h3, (okE_iff h _ _).mp h4, (okE_iff h _ _).mp h5⟩
  · intro x y; simp only [okE_symm _ _ x y]

/-! ### Symmetry -/

def conj {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin N) : Fin N → Fin N := fun z => σ (f (σ.symm z))

lemma conj_pm {N : ℕ} (σ : Equiv.Perm (Fin N)) {f : Fin N → Fin N} (h : IsPM f) : IsPM (conj σ f) := by
  intro x
  have := h (σ.symm x)
  simp only [conj, Equiv.symm_apply_apply, this.1, Equiv.apply_symm_apply, true_and]
  intro h2; exact this.2 (by rw [Equiv.eq_symm_apply]; exact h2)

lemma lk_cons (u v : V) (acc : List (V × V)) (z : V) :
    lk ((u, v) :: acc) z = if z = u then v else if z = v then u else lk acc z := by
  simp only [lk, Bool.cond_eq_ite, Nat.beq_eq, Fin.ext_iff]

lemma chk_sound (b : ℕ → Bool) (σ : Equiv.Perm V) {f : V → V} (hf : IsPM f) :
    ∀ (n : ℕ) (rem : List V) (r : ℕ) (acc : List (V × V)), rem.Nodup → rem.length = 2 * n →
    (∀ x ∈ rem, f x ∈ rem) → (∀ z, z ∉ rem → lk acc (σ z) = σ (f z)) → chk b σ n rem r acc = true →
    b (rk f n rem r) = true → b (rk (conj σ f) 6 R 0) = true := by
  intro n
  induction n with
  | zero =>
    intro rem r acc _ hl _ hacc hc hb
    obtain rfl : rem = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    have : lk acc = conj σ f := by
      funext z
      have := hacc (σ.symm z) (by simp)
      rwa [Equiv.apply_symm_apply] at this
    simp only [chk, rk] at hc hb
    rw [hb, this] at hc
    simpa using hc
  | succ n ih =>
    intro rem r acc hnd hl hcl hacc hc hb
    match rem, hl with
    | [], hl => simp at hl
    | x::xs, hl =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hfx : f x ∈ xs := (List.mem_cons.mp (hcl x (by simp))).resolve_left (hf x).2
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hfx
    have hm := mem_eraseIdx' hxs i hi
    rw [he] at hm
    simp only [chk, List.all_eq_true] at hc
    have hc' := hc (xs[i], i) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hi])
    simp only [he] at hc'
    rw [rk_step hxs i hi he.symm] at hb
    refine ih _ _ _ (hxs.eraseIdx i) (by rw [List.length_eraseIdx_of_lt hi]; simp at hl; omega) ?_ ?_ hc' hb
    · intro z hz
      have hz' := (hm z).mp hz
      refine (hm _).mpr ⟨(List.mem_cons.mp (hcl z (by simp [hz'.1]))).resolve_left ?_, ?_⟩
      · intro h; exact hz'.2 (by rw [← h, (hf z).1])
      · intro h; exact hx (by rw [← (hf x).1, ← h, (hf z).1]; exact hz'.1)
    · intro z hz
      rw [lk_cons]
      by_cases h1 : z = x
      · simp [h1]
      by_cases h2 : z = f x
      · subst h2; simp [(hf x).1, (hf x).2]
      rw [if_neg (fun h => h1 (σ.injective h)), if_neg (fun h => h2 (σ.injective h))]
      refine hacc z fun h => ?_
      exact hz ((hm z).mpr ⟨(List.mem_cons.mp h).resolve_left h1, h2⟩)

lemma D_inv (b : ℕ → Bool) (σ : Equiv.Perm V) (h : chk b σ 6 R 0 [] = true) :
    ∀ f ∈ D b, conj σ f ∈ D b := by
  intro f hf
  simp only [D, mem_filter, mem_univ, true_and] at hf ⊢
  exact ⟨conj_pm σ hf.1, chk_sound b σ hf.1 6 R 0 [] R_nodup R_len (fun x _ => mem_R _)
    (fun z hz => absurd (mem_R z) hz) h hf.2⟩

lemma conj_injective {N : ℕ} (σ : Equiv.Perm (Fin N)) : Function.Injective (conj σ) := by
  intro f g h
  funext x
  have := congrFun h (σ x)
  simpa [conj] using this

/-- The index condition for all triples containing the edge `ab`. -/
def Q (b : ℕ → Bool) (k : ℕ) (a a' : V) : Prop :=
  ∀ c d e g : V, [a, a', c, d, e, g].Nodup → (containing (D b) a a' c d e g).card = k

lemma Q_conj {b : ℕ → Bool} {k : ℕ} (σ : Equiv.Perm V) (h : ∀ f ∈ D b, conj σ f ∈ D b) {a a' : V}
    (hq : Q b k a a') : Q b k (σ a) (σ a') := by
  have himg : (D b).image (conj σ) = D b :=
    eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective _ (conj_injective σ)).ge
  intro c d e g hnd
  have hnd' : [a, a', σ.symm c, σ.symm d, σ.symm e, σ.symm g].Nodup := by
    have := hnd.map σ.symm.injective
    simpa using this
  have e : containing (D b) (σ a) (σ a') c d e g
      = (containing (D b) a a' (σ.symm c) (σ.symm d) (σ.symm e) (σ.symm g)).image (conj σ) := ?_
  · rw [e, card_image_of_injective _ (conj_injective σ)]
    exact hq _ _ _ _ hnd'
  ext f
  simp only [containing, mem_filter, mem_image]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← himg] at h1
    obtain ⟨g', hg', rfl⟩ := mem_image.mp h1
    refine ⟨g', ⟨hg', ?_, ?_, ?_⟩, rfl⟩
    · simpa [conj] using h2
    · rw [← h3]; simp [conj]
    · rw [← h4]; simp [conj]
  · rintro ⟨g', ⟨hg', h2, h3, h4⟩, rfl⟩
    exact ⟨h _ hg', by simp [conj, h2], by simp [conj, h3], by simp [conj, h4]⟩

lemma swap_iff {N : ℕ} {f : Fin N → Fin N} (hf : IsPM f) (a b : Fin N) : f a = b ↔ f b = a :=
  ⟨fun h => by rw [← h, (hf a).1], fun h => by rw [← h, (hf b).1]⟩

lemma D_pm {b : ℕ → Bool} {f : V → V} (h : f ∈ D b) : IsPM f := by
  simp only [D, mem_filter] at h; exact h.2.1

lemma swap2 (b : ℕ → Bool) (a a' c d e g : V) :
    containing (D b) a a' c d e g = containing (D b) a a' d c e g :=
  by
  ext f
  simp only [containing, mem_filter]
  exact and_congr_right fun hf => by rw [swap_iff (D_pm hf) c d]

lemma swap3 (b : ℕ → Bool) (a a' c d e g : V) :
    containing (D b) a a' c d e g = containing (D b) a a' c d g e :=
  by
  ext f
  simp only [containing, mem_filter]
  exact and_congr_right fun hf => by rw [swap_iff (D_pm hf) e g]

lemma swap23 (b : ℕ → Bool) (a a' c d e g : V) :
    containing (D b) a a' c d e g = containing (D b) a a' e g c d :=
  by
  ext f
  simp only [containing, mem_filter]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩⟩

lemma swap12 (b : ℕ → Bool) (a a' c d e g : V) :
    containing (D b) a a' c d e g = containing (D b) c d a a' e g :=
  by
  ext f
  simp only [containing, mem_filter]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4⟩⟩

lemma Q01 {b : ℕ → Bool} {k : ℕ} (h : test b k = true) : Q b k 0 1 := by
  have base : ∀ c d e g : V, [0, 1, c, d, e, g].Nodup → c < d → e < g → c < e →
      (containing (D b) 0 1 c d e g).card = k := by
    intro c d e g hnd h1 h2 h3
    have hl : ∀ x : V, x ≠ 0 → x ≠ 1 → x ∈ ([2,3,4,5,6,7,8,9,10,11] : List V) := by decide
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨-, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1, -⟩ := hnd
    unfold test at h
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp h c (hl c (Ne.symm a1) (Ne.symm b1))) d (hl d (Ne.symm a2) (Ne.symm b2))
    have n1 : Nat.ble d.val c.val = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Nat.ble_eq] at h; rw [Fin.lt_def] at h1; omega
    rw [n1] at h4
    rw [cond_false] at h4
    replace h4 := List.all_eq_true.mp h4
    have h5 := h4 e (hl e (Ne.symm a3) (Ne.symm b3))
    have n2 : (Nat.ble e.val c.val || Nat.beq e.val d.val) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      rw [Fin.lt_def] at h3
      rcases h with h | h
      · omega
      · exact d1 (Fin.ext h).symm
    rw [n2] at h5
    rw [cond_false] at h5
    replace h5 := List.all_eq_true.mp h5
    have h6 := h5 g (hl g (Ne.symm a4) (Ne.symm b4))
    have n3 : (Nat.ble g.val e.val || Nat.beq g.val d.val) = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      rw [Fin.lt_def] at h2
      rcases h with h | h
      · omega
      · exact d2 (Fin.ext h).symm
    rw [n3] at h6
    rw [cond_false, Nat.beq_eq] at h6
    rw [card_containing, h6]
  have step1 : ∀ c d e g : V, [0, 1, c, d, e, g].Nodup → c < d → e < g →
      (containing (D b) 0 1 c d e g).card = k := by
    intro c d e g hnd h1 h2
    rcases lt_trichotomy c e with h | h | h
    · exact base c d e g hnd h1 h2 h
    · simp [h] at hnd
    · rw [swap23]
      refine base e g c d ?_ h2 h1 h
      have : List.Perm [0, 1, c, d, e, g] [0, 1, e, g, c, d] :=
        ((List.perm_append_comm (l₁ := [c, d]) (l₂ := [e, g])).cons 1).cons 0
      exact this.nodup_iff.mp hnd
  have step2 : ∀ c d e g : V, [0, 1, c, d, e, g].Nodup → c < d →
      (containing (D b) 0 1 c d e g).card = k := by
    intro c d e g hnd h1
    rcases lt_trichotomy e g with h | h | h
    · exact step1 c d e g hnd h1 h
    · simp [h] at hnd
    · rw [swap3]
      refine step1 c d g e ?_ h1 h
      exact ((((((List.Perm.swap g e []).cons d).cons c).cons 1).cons 0).nodup_iff).mp hnd
  intro c d e g hnd
  rcases lt_trichotomy c d with h | h | h
  · exact step2 c d e g hnd h
  · simp [h] at hnd
  · rw [swap2]
    refine step2 d c e g ?_ h
    exact ((((List.Perm.swap d c [e, g]).cons 1).cons 0).nodup_iff).mp hnd

noncomputable def s₁ : Equiv.Perm V := Equiv.ofBijective σ₁ (by decide)
noncomputable def s₂ : Equiv.Perm V := Equiv.ofBijective σ₂ (by decide)

lemma reach : ∀ a a' : V, a ≠ a' → a ≠ 11 → a' ≠ 11 → ∃ i : Fin 10, ∃ j : Fin 11,
    σ₁^[j.val] (σ₂^[i.val] 0) = a ∧ σ₁^[j.val] (σ₂^[i.val] 1) = a' := by
  decide +kernel

lemma index_of {b : ℕ → Bool} {k : ℕ} (h : test b k = true) (h1 : ∀ f ∈ D b, conj s₁ f ∈ D b)
    (h2 : ∀ f ∈ D b, conj s₂ f ∈ D b) (a a' c d e g : V) (hnd : [a, a', c, d, e, g].Nodup) :
    (containing (D b) a a' c d e g).card = k := by
  have q1 : ∀ j x y, Q b k x y → Q b k (σ₁^[j] x) (σ₁^[j] y) := by
    intro j
    induction j with
    | zero => exact fun x y h => h
    | succ j ih => intro x y h; exact ih _ _ (Q_conj s₁ h1 h)
  have q2 : ∀ j x y, Q b k x y → Q b k (σ₂^[j] x) (σ₂^[j] y) := by
    intro j
    induction j with
    | zero => exact fun x y h => h
    | succ j ih => intro x y h; exact ih _ _ (Q_conj s₂ h2 h)
  have all : ∀ x y : V, x ≠ y → x ≠ 11 → y ≠ 11 → Q b k x y := by
    intro x y h3 h4 h5
    obtain ⟨i, j, rfl, rfl⟩ := reach x y h3 h4 h5
    exact q1 _ _ _ (q2 _ _ _ (Q01 h))
  have hnd2 := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd2
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, -⟩ := hnd2
  by_cases h3 : a ≠ 11 ∧ a' ≠ 11
  · exact all a a' a0 h3.1 h3.2 _ _ _ _ hnd
  · have h4 : c ≠ 11 ∧ d ≠ 11 := by
      constructor <;> rintro rfl <;> apply h3 <;> constructor <;> assumption
    rw [swap12]
    refine all c d c1 h4.1 h4.2 _ _ _ _ ?_
    have : List.Perm [a, a', c, d, e, g] [c, d, a, a', e, g] :=
      (List.perm_append_comm (l₁ := [a, a']) (l₂ := [c, d])).append_right [e, g]
    exact this.nodup_iff.mp hnd

/-! ### At most 10 points -/

/-- All perfect matchings. -/
def allPM (N : ℕ) : Finset (Fin N → Fin N) := univ.filter IsPM

lemma mem_allPM {N : ℕ} {f : Fin N → Fin N} : f ∈ allPM N ↔ IsPM f := by simp [allPM]

lemma exists_not_mem {N : ℕ} (S : Finset (Fin N)) (h : S.card < N) : ∃ x, x ∉ S := by
  by_contra hc
  push Not at hc
  have : S = univ := eq_univ_iff_forall.mpr hc
  rw [this, card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

lemma exists_triple {N : ℕ} (hN : 6 ≤ N) {f : Fin N → Fin N} (hf : IsPM f) :
    ∃ a c e, [a, f a, c, f c, e, f e].Nodup := by
  obtain ⟨a, -⟩ := exists_not_mem (∅ : Finset (Fin N)) (by simp; omega)
  obtain ⟨c, hc⟩ := exists_not_mem {a, f a} (lt_of_le_of_lt card_le_two (by omega))
  obtain ⟨e, he⟩ := exists_not_mem {a, f a, c, f c} (lt_of_le_of_lt card_le_four (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hc he
  have h1 : f a ≠ f c := fun h => hc.1 (by rw [← (hf a).1, h, (hf c).1])
  have h2 : f a ≠ f e := fun h => he.1 (by rw [← (hf a).1, h, (hf e).1])
  have h3 : f c ≠ f e := fun h => he.2.2.1 (by rw [← (hf c).1, h, (hf e).1])
  have h4 : a ≠ f c := fun h => hc.2 (by rw [h, (hf c).1])
  have h5 : a ≠ f e := fun h => he.2.1 (by rw [h, (hf e).1])
  have h6 : c ≠ f e := fun h => he.2.2.2 (by rw [h, (hf e).1])
  refine ⟨a, c, e, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true]
  exact ⟨⟨(hf a).2.symm, Ne.symm hc.1, h4, Ne.symm he.1, h5⟩, ⟨Ne.symm hc.2, h1, Ne.symm he.2.1, h2⟩,
    ⟨(hf c).2.symm, Ne.symm he.2.2.1, h6⟩, ⟨Ne.symm he.2.2.2, h3⟩, (hf e).2.symm⟩

lemma index_pos {N k : ℕ} (hN : 6 ≤ N) {D : Finset (Fin N → Fin N)} (h : IsFactorisation D k) : 0 < k := by
  obtain ⟨f, hf⟩ := h.nonempty
  obtain ⟨a, c, e, hn⟩ := exists_triple hN (h.pm f hf)
  rw [← h.index _ _ _ _ _ _ hn]
  exact card_pos.mpr ⟨f, by simp [containing, hf]⟩

/-- On 6 or 8 points three edges determine the matching, so every factorisation is trivial. -/
lemma trivial_of_le_eight {N k : ℕ} (hN : 6 ≤ N) (hN' : N ≤ 8) {D : Finset (Fin N → Fin N)}
    (h : IsFactorisation D k) : ¬ Nontrivial D := by
  rintro ⟨f, hf, hfD⟩
  obtain ⟨a, c, e, hn⟩ := exists_triple hN hf
  have h1 : 0 < (containing D a (f a) c (f c) e (f e)).card := by
    rw [h.index _ _ _ _ _ _ hn]; exact index_pos hN h
  obtain ⟨g, hg⟩ := card_pos.mp h1
  simp only [containing, mem_filter] at hg
  obtain ⟨hgD, g1, g2, g3⟩ := hg
  have hgp := h.pm g hgD
  apply hfD
  have : g = f := by
    funext x
    by_contra hx
    set S : Finset (Fin N) := [a, f a, c, f c, e, f e].toFinset with hS
    have hSc : S.card = 6 := List.toFinset_card_of_nodup hn
    have hSm : ∀ y, y ∈ S ↔ y = a ∨ y = f a ∨ y = c ∨ y = f c ∨ y = e ∨ y = f e := by
      intro y; simp [hS]
    have hgS : ∀ y ∈ S, g y = f y := by
      intro y hy
      rcases (hSm y).mp hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact g1
      · rw [(hf a).1]; exact (swap_iff hgp _ _).mp g1
      · exact g2
      · rw [(hf c).1]; exact (swap_iff hgp _ _).mp g2
      · exact g3
      · rw [(hf e).1]; exact (swap_iff hgp _ _).mp g3
    have hfS : ∀ y ∈ S, f y ∈ S := by
      intro y hy
      rcases (hSm y).mp hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hSm, (hf _).1]
    have xS : x ∉ S := fun h => hx (hgS x h)
    have fS : f x ∉ S := fun h => xS (by have := hfS _ h; rwa [(hf x).1] at this)
    have gS : g x ∉ S := fun h => xS (by have := hfS _ h; rwa [← hgS _ h, (hgp x).1] at this)
    have : (insert x (insert (f x) (insert (g x) S))).card = 9 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem gS, hSc]
      · simp only [mem_insert, not_or]; exact ⟨fun h => hx h.symm, fS⟩
      · simp only [mem_insert, not_or]; exact ⟨(hf x).2.symm, (hgp x).2.symm, xS⟩
    have h2 := card_le_univ (insert x (insert (f x) (insert (g x) S)))
    rw [this, Fintype.card_fin] at h2
    omega
  rw [← this]; exact hgD

abbrev W := Fin 10

def mk (l : List (W × W)) (z : W) : W :=
  match l with
  | [] => z
  | (u, v) :: t => if z = u then v else if z = v then u else mk t z

lemma step {f : W → W} (hf : IsPM f) {a b c d e g p q r s : W} (hall : ∀ x : W, x ∈ [a,b,c,d,e,g,p,q,r,s])
    (hnd : [a,b,c,d,e,g,p,q,r,s].Nodup) (h1 : f a = b) (h2 : f c = d) (h3 : f e = g) :
    (f p = q ∧ f r = s) ∨ (f p = r ∧ f q = s) ∨ (f p = s ∧ f q = r) := by
  have h1' := (swap_iff hf _ _).mp h1
  have h2' := (swap_iff hf _ _).mp h2
  have h3' := (swap_iff hf _ _).mp h3
  have key : ∀ x y : W, f x = y → f y = x := fun x y h => (swap_iff hf x y).mp h
  have hp := hall (f p)
  have hq := hall (f q)
  have hr := hall (f r)
  have np := (hf p).2; have nq := (hf q).2; have nr := (hf r).2
  have kp := key p; have kq := key q; have kr := key r
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
    List.nodup_nil, and_true] at hnd hp hq hr
  grind

lemma base_three : (containing (allPM 10) 0 1 2 3 4 5).card = 3 := by
  have : containing (allPM 10) 0 1 2 3 4 5 = {mk [(0,1),(2,3),(4,5),(6,7),(8,9)],
      mk [(0,1),(2,3),(4,5),(6,8),(7,9)], mk [(0,1),(2,3),(4,5),(6,9),(7,8)]} := by
    ext f
    simp only [containing, mem_filter, mem_allPM, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hf, h1, h2, h3⟩
      have h1' := (swap_iff hf _ _).mp h1
      have h2' := (swap_iff hf _ _).mp h2
      have h3' := (swap_iff hf _ _).mp h3
      rcases step hf (p := 6) (q := 7) (r := 8) (s := 9) (by decide) (by decide) h1 h2 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩
      · left
        have h4' := (swap_iff hf _ _).mp h4
        have h5' := (swap_iff hf _ _).mp h5
        funext x; fin_cases x <;> assumption
      · right; left
        have h4' := (swap_iff hf _ _).mp h4
        have h5' := (swap_iff hf _ _).mp h5
        funext x; fin_cases x <;> assumption
      · right; right
        have h4' := (swap_iff hf _ _).mp h4
        have h5' := (swap_iff hf _ _).mp h5
        funext x; fin_cases x <;> assumption
    · rintro (rfl | rfl | rfl) <;> decide
  rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]; intro h; exact absurd (congrFun h 6) (by decide)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => absurd (congrFun h 6) (by decide), fun h => absurd (congrFun h 6) (by decide)⟩

lemma exists_perm {a b c d e g : W} (h : [a,b,c,d,e,g].Nodup) :
    ∃ σ : Equiv.Perm W, σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e ∧ σ 5 = g := by
  let l := [a,b,c,d,e,g] ++ (univ \ [a,b,c,d,e,g].toFinset).toList
  have hl : l.length = 10 := by
    simp only [l, List.length_append, length_toList]
    rw [card_sdiff_of_subset (subset_univ _), List.toFinset_card_of_nodup h]; simp
  have hn : l.Nodup := by
    refine List.nodup_append.mpr ⟨h, nodup_toList _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [mem_toList, mem_sdiff, List.mem_toFinset] at hy
    exact hy.2 hx
  let τ : W → W := fun i => l[i.val]'(by rw [hl]; exact i.2)
  have hτ : Function.Injective τ := by
    intro i j hij
    exact Fin.ext (hn.getElem_inj_iff.mp hij)
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma three {a b c d e g : W} (h : [a,b,c,d,e,g].Nodup) : (containing (allPM 10) a b c d e g).card = 3 := by
  obtain ⟨σ, rfl, rfl, rfl, rfl, rfl, rfl⟩ := exists_perm h
  rw [← base_three, ← card_image_of_injective (containing (allPM 10) 0 1 2 3 4 5) (conj_injective σ)]
  refine congrArg Finset.card (Finset.ext fun f => ?_)
  simp only [containing, mem_filter, mem_image, mem_allPM]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨conj σ.symm f, ⟨conj_pm _ h1, ?_, ?_, ?_⟩, ?_⟩
    · simp [conj, h2]
    · simp [conj, h3]
    · simp [conj, h4]
    · funext x; simp [conj]
  · rintro ⟨g', ⟨hg', h2, h3, h4⟩, rfl⟩
    exact ⟨conj_pm _ hg', by simp [conj, h2], by simp [conj, h3], by simp [conj, h4]⟩

/-- A certificate: split on the edges `ab`, `cd` (with `89`); the other points are `p, q, r, s`. -/
inductive Tree
  | x : Tree
  | n (a b c d p q r s : W) (t₁ t₂ t₃ : Tree) : Tree

/-- `m` and some member of `L` are different and share three edges, one of them `89`. -/
def clash (m : W → W) (L : List (W → W)) : Bool :=
  L.any fun g => decide (∃ a c : W, [8, 9, a, m a, c, m c].Nodup ∧ g a = m a ∧ g c = m c) && decide (∃ x, g x ≠ m x)

def agree (m : W → W) (l : List (W × W)) : Bool := l.all fun e => decide (m e.1 = e.2 ∧ m e.2 = e.1)

def verify : Tree → List (W → W) → Bool
  | .x, _ => false
  | .n a b c d p q r s t₁ t₂ t₃, L =>
    let l₁ := [(8, 9), (a, b), (c, d), (p, q), (r, s)]
    let l₂ := [(8, 9), (a, b), (c, d), (p, r), (q, s)]
    let l₃ := [(8, 9), (a, b), (c, d), (p, s), (q, r)]
    decide ([8, 9, a, b, c, d, p, q, r, s].Nodup ∧ ∀ x : W, x ∈ [8, 9, a, b, c, d, p, q, r, s]) &&
    agree (mk l₁) l₁ && agree (mk l₂) l₂ && agree (mk l₃) l₃ &&
    (clash (mk l₁) L || verify t₁ (mk l₁ :: L)) && (clash (mk l₂) L || verify t₂ (mk l₂ :: L)) &&
    (clash (mk l₃) L || verify t₃ (mk l₃ :: L))

lemma eq_mk {f m : W → W} (hf : IsPM f) {a b c d p q r s : W}
    (hall : ∀ x : W, x ∈ [8, 9, a, b, c, d, p, q, r, s])
    (hm : agree m [(8, 9), (a, b), (c, d), (p, q), (r, s)] = true)
    (h0 : f 8 = 9) (h1 : f a = b) (h2 : f c = d) (h3 : f p = q) (h4 : f r = s) : f = m := by
  simp only [agree, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, a9, a10⟩ := hm
  have h0' := (swap_iff hf _ _).mp h0
  have h1' := (swap_iff hf _ _).mp h1
  have h2' := (swap_iff hf _ _).mp h2
  have h3' := (swap_iff hf _ _).mp h3
  have h4' := (swap_iff hf _ _).mp h4
  funext x
  have hx := hall x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [*]

lemma verify_sound (P : (W → W) → Prop)
    (hP : ∀ a b c d : W, [8, 9, a, b, c, d].Nodup → ∃! f, (IsPM f ∧ P f) ∧ f 8 = 9 ∧ f a = b ∧ f c = d) :
    ∀ (t : Tree) (L : List (W → W)), (∀ g ∈ L, (IsPM g ∧ P g) ∧ g 8 = 9) → verify t L = false := by
  have hclash : ∀ (m : W → W) (L : List (W → W)), (∀ g ∈ L, (IsPM g ∧ P g) ∧ g 8 = 9) →
      (IsPM m ∧ P m) → m 8 = 9 → clash m L = false := by
    intro m L hL hm h8
    rw [Bool.eq_false_iff]
    intro hc
    simp only [clash, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨g, hg, ⟨a, c, hn, h1, h2⟩, x, hx⟩ := hc
    have hg' := hL g hg
    exact hx (congrFun ((hP _ _ _ _ hn).unique ⟨hg'.1, hg'.2, h1, h2⟩ ⟨hm, h8, rfl, rfl⟩) x)
  intro t
  induction t with
  | x => intro L _; rfl
  | n a b c d p q r s t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    intro L hL
    rw [Bool.eq_false_iff]
    intro h
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hnd, hall⟩, a1⟩, a2⟩, a3⟩, v1⟩, v2⟩, v3⟩ := h
    have hn6 : [8, 9, a, b, c, d].Nodup := by
      have : [8, 9, a, b, c, d].Sublist [8, 9, a, b, c, d, p, q, r, s] :=
        List.sublist_append_left [8, 9, a, b, c, d] [p, q, r, s]
      exact hnd.sublist this
    obtain ⟨f, ⟨hf, h8, h1, h2⟩, -⟩ := hP a b c d hn6
    have fin : ∀ (m : W → W) (t : Tree), f = m →
        (∀ L, (∀ g ∈ L, (IsPM g ∧ P g) ∧ g 8 = 9) → verify t L = false) →
        (clash m L || verify t (m :: L)) = true → False := by
      rintro m t rfl ih hv
      rw [hclash f L hL hf h8, Bool.false_or, ih (f :: L)] at hv
      · exact absurd hv (by simp)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hf, h8⟩
        · exact hL g hg
    rcases step hf.1 hall hnd h8 h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact fin _ _ (eq_mk hf.1 hall a1 h8 h1 h2 h3 h4) ih₁ v1
    · refine fin _ _ (eq_mk hf.1 (fun x => ?_) a2 h8 h1 h2 h3 h4) ih₂ v2
      have := hall x; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto
    · refine fin _ _ (eq_mk hf.1 (fun x => ?_) a3 h8 h1 h2 h3 h4) ih₃ v3
      have := hall x; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; tauto

open Tree in
def tree : Tree := n 1 7 4 6 0 2 3 5 (n 0 2 1 3 4 5 6 7 (n 0 2 5 6 1 3 4 7 x (n 0 2 1 5 3 4 6 7 x (n 0 2 1 6 3 4 5 7 (n 0 7 2 3 1 4 5 6 x (n 2 3 5 7 0 1 4 6 x x (n 2 3 6 7 0 1 4 5 x x x)) (n 0 7 3 5 1 2 4 6 x (n 0 7 1 5 2 3 4 6 x x x) x)) x x) x) x) x (n 0 2 1 5 3 4 6 7 (n 0 2 1 6 3 4 5 7 x x (n 0 2 5 7 1 3 4 6 x (n 0 7 2 3 1 4 5 6 (n 0 7 3 5 1 2 4 6 x x (n 0 7 1 5 2 3 4 6 x x x)) (n 2 4 3 6 0 1 5 7 x (n 0 4 3 6 1 2 5 7 x (n 2 5 3 6 0 1 4 7 (n 2 5 4 6 0 1 3 7 x x x) x x) x) x) x) x)) x x)) (n 0 4 3 6 1 2 5 7 (n 1 5 2 7 0 3 4 6 x x (n 2 5 3 6 0 1 4 7 (n 0 1 3 4 2 5 6 7 x (n 1 4 3 6 0 2 5 7 x (n 0 5 1 7 2 3 4 6 x x x) x) x) x (n 0 6 1 4 2 3 5 7 (n 2 4 3 6 0 1 5 7 x (n 0 6 2 4 1 3 5 7 x x x) x) x x))) (n 0 6 3 4 1 2 5 7 (n 2 5 3 6 0 1 4 7 (n 0 1 3 4 2 5 6 7 x x (n 2 4 3 6 0 1 5 7 x (n 1 7 3 4 0 2 5 6 x x x) x)) x (n 0 6 1 4 2 3 5 7 x x (n 3 6 4 7 0 1 2 5 x x (n 1 7 2 4 0 3 5 6 x x x)))) x x) x) (n 0 7 2 3 1 4 5 6 (n 2 3 5 7 0 1 4 6 x (n 2 3 6 7 0 1 4 5 (n 0 6 2 3 1 4 5 7 x (n 0 4 3 6 1 2 5 7 x (n 2 5 3 6 0 1 4 7 (n 2 4 3 6 0 1 5 7 x x x) x x) (n 1 7 3 4 0 2 5 6 (n 0 1 3 4 2 5 6 7 x (n 1 5 3 4 0 2 6 7 x x x) x) x x)) x) x x) x) x (n 2 3 5 7 0 1 4 6 x x (n 2 3 6 7 0 1 4 5 x (n 0 1 2 3 4 5 6 7 x x (n 0 4 3 6 1 2 5 7 (n 2 5 3 6 0 1 4 7 x x (n 2 4 3 6 0 1 5 7 x x x)) x (n 1 6 3 7 0 2 4 5 x x (n 0 4 1 2 3 5 6 7 x x (n 1 4 3 7 0 2 5 6 x x x))))) x)))

set_option maxRecDepth 100000 in
lemma verify_tree : verify tree [] = true := by decide +kernel

/-- There is no set of matchings of 10 points in which every triple of disjoint edges lies in exactly
one member (Corollary 4.17 of Bamberg and Klawuhn). -/
lemma no_index_one (P : (W → W) → Prop)
    (hP : ∀ a b c d : W, [8, 9, a, b, c, d].Nodup → ∃! f, (IsPM f ∧ P f) ∧ f 8 = 9 ∧ f a = b ∧ f c = d) :
    False := by
  have h1 := verify_sound P hP tree [] (by intro g hg; exact absurd hg List.not_mem_nil)
  have h2 : verify tree [] = true := verify_tree
  rw [h1] at h2; exact absurd h2 (by simp)

lemma trivial_ten {k : ℕ} {D : Finset (W → W)} (h : IsFactorisation D k) : ¬ Nontrivial D := by
  rintro ⟨f, hf, hfD⟩
  have hsub : ∀ a b c d e g, containing D a b c d e g ⊆ containing (allPM 10) a b c d e g := by
    intro a b c d e g x hx
    simp only [containing, mem_filter, mem_allPM] at hx ⊢
    exact ⟨h.pm x hx.1, hx.2⟩
  have hk0 := index_pos (by norm_num) h
  have hk3 : k < 3 := by
    obtain ⟨a, c, e, hn⟩ := exists_triple (by norm_num) hf
    rw [← h.index _ _ _ _ _ _ hn, ← three hn]
    refine card_lt_card ⟨hsub _ _ _ _ _ _, fun hs => hfD ?_⟩
    have : f ∈ containing (allPM 10) a (f a) c (f c) e (f e) := by simp [containing, mem_allPM, hf]
    exact (mem_filter.mp (hs this)).1
  interval_cases k
  · refine no_index_one (fun f => f ∈ D) fun a b c d hn => ?_
    obtain ⟨m, hm⟩ := card_eq_one.mp (h.index _ _ _ _ _ _ hn)
    have hm' : ∀ f, f ∈ D ∧ f 8 = 9 ∧ f a = b ∧ f c = d ↔ f = m := by
      intro f
      have := congrArg (f ∈ ·) hm
      simpa only [containing, mem_filter, mem_singleton, eq_iff_iff] using this
    refine ⟨m, ?_, ?_⟩
    · have := (hm' m).mpr rfl; exact ⟨⟨h.pm m this.1, this.1⟩, this.2⟩
    · rintro y ⟨⟨_, h1⟩, h2⟩; exact (hm' y).mp ⟨h1, h2⟩
  · refine no_index_one (fun f => f ∉ D) fun a b c d hn => ?_
    have h1 : (containing (allPM 10) 8 9 a b c d \ containing D 8 9 a b c d).card = 1 := by
      rw [card_sdiff_of_subset (hsub _ _ _ _ _ _), three hn, h.index _ _ _ _ _ _ hn]
    obtain ⟨m, hm⟩ := card_eq_one.mp h1
    have hm' : ∀ f, (IsPM f ∧ f ∉ D) ∧ f 8 = 9 ∧ f a = b ∧ f c = d ↔ f = m := by
      intro f
      have := congrArg (f ∈ ·) hm
      simp only [containing, mem_filter, mem_singleton, eq_iff_iff, mem_sdiff, mem_allPM] at this
      rw [← this]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun h => h2 h.1⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, fun h => h2 ⟨h, h3⟩⟩, h3⟩⟩
    exact ⟨m, (hm' m).mpr rfl, fun y hy => (hm' y).mp hy⟩

/-! ### The designs on 12 points and the main theorem -/

lemma fact_of {b : ℕ → Bool} {k : ℕ} (hk : 0 < k) (h : test b k = true) (h1 : ∀ f ∈ D b, conj s₁ f ∈ D b)
    (h2 : ∀ f ∈ D b, conj s₂ f ∈ D b) : IsFactorisation (D b) k where
  nonempty := by
    have := index_of h h1 h2 0 1 2 3 4 5 (by decide)
    obtain ⟨f, hf⟩ := card_pos.mp (this ▸ hk)
    exact ⟨f, (mem_filter.mp hf).1⟩
  pm := fun f hf => D_pm hf
  index := index_of h h1 h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test6 : test (bit B6) 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv6_1 : chk (bit B6) σ₁ 6 R 0 [] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv6_2 : chk (bit B6) σ₂ 6 R 0 [] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test7 : test (bit B7) 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv7_1 : chk (bit B7) σ₁ 6 R 0 [] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inv7_2 : chk (bit B7) σ₂ 6 R 0 [] = true := by decide +kernel

lemma fact6 : IsFactorisation (D (bit B6)) 6 :=
  fact_of (by norm_num) test6 (D_inv _ s₁ inv6_1) (D_inv _ s₂ inv6_2)

lemma fact7 : IsFactorisation (D (bit B7)) 7 :=
  fact_of (by norm_num) test7 (D_inv _ s₁ inv7_1) (D_inv _ s₂ inv7_2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma test15 : test (fun _ => true) 15 = true := by decide +kernel

lemma D_all : D (fun _ => true) = allPM 12 := by
  ext f; simp [D, mem_allPM]

/-- Every triple lies in 15 perfect matchings of 12 points. -/
lemma fact15 : IsFactorisation (allPM 12) 15 := by
  rw [← D_all]
  refine fact_of (by norm_num) test15 ?_ ?_ <;>
  · intro f hf
    rw [D_all, mem_allPM] at hf ⊢
    exact conj_pm _ hf

/-- The complement of a design of index `k < 15` on 12 points is a design of index `15 - k`. -/
lemma compl {E : Finset (V → V)} {k : ℕ} (h : IsFactorisation E k) (hk : k < 15) :
    IsFactorisation (allPM 12 \ E) (15 - k) ∧ Nontrivial (allPM 12 \ E) ∧ Nontrivial E := by
  have hidx : ∀ a b c d e g : V, [a, b, c, d, e, g].Nodup →
      (containing (allPM 12 \ E) a b c d e g).card = 15 - k := by
    intro a b c d e g hn
    have h1 : containing (allPM 12 \ E) a b c d e g = containing (allPM 12) a b c d e g \ containing E a b c d e g := by
      ext f; simp only [containing, mem_filter, mem_sdiff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun h => h2 h.1⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, fun h => h2 ⟨h, h3⟩⟩, h3⟩⟩
    have h2 : containing E a b c d e g ⊆ containing (allPM 12) a b c d e g := by
      intro f hf; simp only [containing, mem_filter, mem_allPM] at hf ⊢; exact ⟨h.pm f hf.1, hf.2⟩
    rw [h1, card_sdiff_of_subset h2, fact15.index _ _ _ _ _ _ hn, h.index _ _ _ _ _ _ hn]
  have hne : (allPM 12 \ E).Nonempty := by
    obtain ⟨f, hf⟩ := card_pos.mp ((hidx 0 1 2 3 4 5 (by decide)) ▸ (by omega : 0 < 15 - k))
    exact ⟨f, (mem_filter.mp hf).1⟩
  have hm : ∀ f, f ∈ allPM 12 \ E ↔ IsPM f ∧ f ∉ E := fun f => by rw [mem_sdiff, mem_allPM]
  refine ⟨⟨hne, fun f hf => ((hm f).mp hf).1, hidx⟩, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h.nonempty
    exact ⟨f, h.pm f hf, fun h2 => ((hm f).mp h2).2 hf⟩
  · obtain ⟨f, hf⟩ := hne
    exact ⟨f, ((hm f).mp hf).1, ((hm f).mp hf).2⟩

/-- On 12 points there are non-trivial factorisations of index 6, 7, 8 and 9. -/
theorem twelve_points : ∀ k ∈ [6, 7, 8, 9], ∃ E : Finset (Fin 12 → Fin 12), IsFactorisation E k ∧ Nontrivial E := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨_, fact6, (compl fact6 (by norm_num)).2.2⟩
  · exact ⟨_, fact7, (compl fact7 (by norm_num)).2.2⟩
  · exact ⟨_, (compl fact7 (by norm_num)).1, (compl fact7 (by norm_num)).2.1⟩
  · exact ⟨_, (compl fact6 (by norm_num)).1, (compl fact6 (by norm_num)).2.1⟩

/-- The least `n ≥ 3` for which `K_{2n}` has a non-trivial `(n-3,1,1,1)`-factorisation is `n = 6`. -/
theorem smallest_order :
    IsLeast {n | 3 ≤ n ∧ ∃ (k : ℕ) (E : Finset (Fin (2 * n) → Fin (2 * n))), IsFactorisation E k ∧ Nontrivial E} 6 := by
  constructor
  · obtain ⟨E, h⟩ := twelve_points 6 (by simp)
    exact ⟨by norm_num, 6, E, h⟩
  · rintro n ⟨h3, k, E, h, hn⟩
    by_contra hc
    have : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl
    · exact trivial_of_le_eight (by norm_num) (by norm_num) h hn
    · exact trivial_of_le_eight (by norm_num) (by norm_num) h hn
    · exact trivial_ten h hn

end MatchingDesigns
#print axioms MatchingDesigns.twelve_points
#print axioms MatchingDesigns.smallest_order
