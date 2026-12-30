
/-! ## From the vertex model to lists of natural numbers -/

namespace CocompLex

open LexFam

/-- Umbrella-free (cocomparability) ordering, as in `LongCycles.lean`. -/
def Cocomp (E : List (ℕ × ℕ)) (σ : List ℕ) : Prop :=
  ∀ i j k : Fin σ.length, i < j → j < k → adj E σ[i] σ[k] = true →
    adj E σ[i] σ[j] = true ∨ adj E σ[j] σ[k] = true

/-- The simple graph on `Fin n` with edge list `E`, as in `LongCycles.lean`. -/
def G (E : List (ℕ × ℕ)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => adj E u.val v.val = true)

section Glue

variable (k : ℕ)

/-- Number of vertices of `G_k`. -/
def nV : ℕ := 4 * k + 2

/-- Vertex numbering: `A_i = i`, `B_i = k+i`, `C_i = 2k+i`, `D_i = 3k+i`, `f = 4k`, `g = 4k+1`. -/
def dec (v : ℕ) : Vx :=
  if v < k then .A (v : ℤ) else if v < 2 * k then .B ((v : ℤ) - k)
  else if v < 3 * k then .C ((v : ℤ) - 2 * k) else if v < 4 * k then .D ((v : ℤ) - 3 * k)
  else if v = 4 * k then .f else .g

def enc : Vx → ℕ
  | .A i => i.toNat
  | .B i => k + i.toNat
  | .C i => 2 * k + i.toNat
  | .D i => 3 * k + i.toNat
  | .f => 4 * k
  | .g => 4 * k + 1

lemma dec_val (v : ℕ) (hv : v < nV k) : Val (k : ℤ) (dec k v) := by
  unfold dec nV at *; split_ifs <;> simp only [Val] <;> omega

lemma enc_dec (v : ℕ) (hv : v < nV k) : enc k (dec k v) = v := by
  unfold dec nV at *; split_ifs <;> simp only [enc] <;> omega

lemma dec_enc (x : Vx) (hx : Val (k : ℤ) x) : dec k (enc k x) = x := by
  cases x <;> simp only [Val] at hx <;> simp only [enc] <;> unfold dec <;> split_ifs <;>
    first | rfl | (exfalso; omega) | (congr 1; push_cast; omega)

lemma enc_lt (x : Vx) (hx : Val (k : ℤ) x) : enc k x < nV k := by
  cases x <;> simp only [Val, enc, nV] at hx ⊢ <;> omega

/-- The edge list of `G_k`. -/
def Ek : List (ℕ × ℕ) :=
  ((List.range (nV k)) ×ˢ (List.range (nV k))).filter
    (fun p => decide (p.1 < p.2) && ad (k : ℤ) (dec k p.1) (dec k p.2))

lemma adj_Ek (u v : ℕ) (hu : u < nV k) (hv : v < nV k) :
    adj (Ek k) u v = ad (k : ℤ) (dec k u) (dec k v) := by
  rw [Bool.eq_iff_iff]
  simp only [adj, Ek, List.any_eq_true, List.mem_filter, List.mem_product, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, _⟩, _, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hab
    · rwa [ad_symm]
  · intro h
    have hne : u ≠ v := by
      rintro rfl; rw [ad_irrefl] at h; exact absurd h (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u, v, ⟨⟨hu, hv⟩, hlt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, ⟨⟨hv, hu⟩, hlt, by rwa [ad_symm]⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- A key on vertices, read on the numbering. -/
def toN (ks : Vx → ℤ) (v : ℕ) : ℕ := (ks (dec k v)).toNat

lemma goodKey_toN (ks : Vx → ℤ) (h : GoodV (k : ℤ) ks) : GoodKey (nV k) (toN k ks) := by
  constructor
  · intro v hv
    have := h.1 _ (dec_val k v hv)
    unfold toN nV at *; omega
  · intro v w hv hw hvw
    have h1 := h.1 _ (dec_val k v hv)
    have h2 := h.1 _ (dec_val k w hw)
    have : ks (dec k v) = ks (dec k w) := by unfold toN at hvw; omega
    have := h.2 _ _ (dec_val k v hv) (dec_val k w hw) this
    rw [← enc_dec k v hv, ← enc_dec k w hw, this]

/-- One sweep, from a certificate on the vertex model. -/
theorem step (ks kt : Vx → ℤ) (hKB : KB (k : ℤ) ks kt) (hs : GoodV (k : ℤ) ks)
    (ht : GoodV (k : ℤ) kt) :
    lexPlus (Ek k) (nV k) (listOfKey (nV k) (toN k ks)) = listOfKey (nV k) (toN k kt) := by
  have gs := goodKey_toN k ks hs
  have gt := goodKey_toN k kt ht
  apply lexPlus_eq _ _ _ _ (listOfKey_nodup gt) (listOfKey_length _ _) (listOfKey_mem gt)
  apply crit_of_keys _ gs gt
  intro a b ha hb hab
  have va := dec_val k a ha
  have vb := dec_val k b hb
  have pa := ht.1 _ va
  have pb := ht.1 _ vb
  have hab' : kt (dec k a) < kt (dec k b) := by unfold toN at hab; omega
  obtain ⟨h1, h2⟩ := hKB _ _ va vb hab'
  refine ⟨?_, ?_⟩
  · intro d hd hkd hdb hda
    have vd := dec_val k d hd
    have pd := ht.1 _ vd
    rw [adj_Ek k _ _ hd hb] at hdb
    rw [adj_Ek k _ _ hd ha] at hda
    obtain ⟨e, ve, hke, hea, heb⟩ :=
      h1 _ vd (by unfold toN at hkd; omega) hdb hda
    have pe := ht.1 _ ve
    refine ⟨enc k e, enc_lt k e ve, ?_, ?_, ?_⟩
    · unfold toN; rw [dec_enc k e ve]; omega
    · rw [adj_Ek k _ _ (enc_lt k e ve) ha, dec_enc k e ve]; exact hea
    · rw [adj_Ek k _ _ (enc_lt k e ve) hb, dec_enc k e ve]; exact heb
  · intro hall
    have := h2 (fun d vd hkd => by
      have hh := hall (enc k d) (enc_lt k d vd) (by
        have pd := ht.1 _ vd
        unfold toN; rw [dec_enc k d vd]; omega)
      rwa [adj_Ek k _ _ (enc_lt k d vd) ha, adj_Ek k _ _ (enc_lt k d vd) hb, dec_enc k d vd] at hh)
    have qa := hs.1 _ va
    have qb := hs.1 _ vb
    unfold toN; omega

/-- The base orderings `S(1/4), R(1/4), S(-1/4), R(-1/4)`. -/
def base : ℕ → Vx → ℤ
  | 0 => SE (k : ℤ)
  | 1 => RE (k : ℤ)
  | 2 => SO (k : ℤ)
  | _ => RO (k : ℤ)

/-- The key of the `t`-th ordering of the sweep sequence: `σ_{4m+r} = base_r ∘ shift^m`. -/
def keyAt (t : ℕ) : Vx → ℤ := fun x => base k (t % 4) ((sh (k : ℤ))^[t / 4] x)

/-- The `t`-th ordering of the sweep sequence, as a list of vertex numbers. -/
noncomputable def Lt (t : ℕ) : List ℕ := listOfKey (nV k) (toN k (keyAt k t))

lemma good_base (hk : 3 ≤ k) (r : ℕ) : GoodV (k : ℤ) (base k r) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  match r with
  | 0 => exact good_SE _ hk'
  | 1 => exact good_RE _ hk'
  | 2 => exact good_SO _ hk'
  | _ + 3 => exact good_RO _ hk'

lemma good_keyAt (hk : 3 ≤ k) (t : ℕ) : GoodV (k : ℤ) (keyAt k t) :=
  good_shn _ (by exact_mod_cast hk) _ (good_base k hk _) _

theorem step_t (hk : 3 ≤ k) (t : ℕ) : lexPlus (Ek k) (nV k) (Lt k t) = Lt k (t + 1) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  unfold Lt
  apply step k _ _ _ (good_keyAt k hk t) (good_keyAt k hk (t + 1))
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ t = 4 * m + r := ⟨t / 4, t % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e1 : (4 * m + r) / 4 = m := by omega
  have e2 : (4 * m + r) % 4 = r := by omega
  interval_cases r
  · have e3 : (4 * m + 0 + 1) / 4 = m := by omega
    have e4 : (4 * m + 0 + 1) % 4 = 1 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C1e _ hk') m
  · have e3 : (4 * m + 1 + 1) / 4 = m := by omega
    have e4 : (4 * m + 1 + 1) % 4 = 2 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C2e _ hk') m
  · have e3 : (4 * m + 2 + 1) / 4 = m := by omega
    have e4 : (4 * m + 2 + 1) % 4 = 3 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    exact KB_shn _ hk' _ _ (C1o _ hk') m
  · have e3 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
    have e4 : (4 * m + 3 + 1) % 4 = 0 := by omega
    unfold keyAt; rw [e1, e2, e3, e4]
    have := KB_shn _ hk' _ _ (C2o _ hk') m
    simp only [SSH_eq] at this
    simpa only [base, Function.iterate_succ_apply'] using this

theorem iter_Lt (hk : 3 ≤ k) (t : ℕ) : (lexPlus (Ek k) (nV k))^[t] (Lt k 0) = Lt k t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, step_t k hk]

/-! ### Iterating the shift -/

lemma nx_emod (hk : (3 : ℤ) ≤ k) (a : ℤ) : nx (k : ℤ) (a % k) = (a + 1) % k := by
  have h0 : 0 ≤ a % (k : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : a % (k : ℤ) < k := Int.emod_lt_of_pos _ (by omega)
  have h1k : (1 : ℤ) % k = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
  rw [Int.add_emod, h1k]
  unfold nx
  split_ifs with h
  · rw [h, Int.emod_self]
  · rw [Int.emod_eq_of_lt (a := a % k + 1) (by omega) (by omega)]

/-- `shift^m` adds `m` to every index, mod `k`. -/
def shm (m : ℕ) : Vx → Vx
  | .A i => .A ((i + m) % k)
  | .B i => .B ((i + m) % k)
  | .C i => .C ((i + m) % k)
  | .D i => .D ((i + m) % k)
  | .f => .f
  | .g => .g

lemma shn_eq (hk : 3 ≤ k) (m : ℕ) (x : Vx) (hx : Val (k : ℤ) x) :
    (sh (k : ℤ))^[m] x = shm k m x := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  induction m with
  | zero =>
    cases x <;> simp only [Val] at hx <;> simp only [Function.iterate_zero, id, shm,
      Nat.cast_zero, add_zero] <;> (try rw [Int.emod_eq_of_lt hx.1 hx.2])
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    cases x <;> simp only [shm, sh, nx_emod k hk', Nat.cast_succ, add_assoc]

lemma shn_k (hk : 3 ≤ k) (x : Vx) (hx : Val (k : ℤ) x) : (sh (k : ℤ))^[k] x = x := by
  rw [shn_eq k hk k x hx]
  cases x <;> simp only [Val] at hx <;> simp only [shm, ← Int.emod_eq_add_self_emod] <;>
    (try rw [Int.emod_eq_of_lt hx.1 hx.2])

lemma listOfKey_congr {n : ℕ} {κ κ' : ℕ → ℕ} (h : GoodKey n κ) (h' : GoodKey n κ')
    (e : ∀ v < n, κ v = κ' v) : listOfKey n κ = listOfKey n κ' := by
  unfold listOfKey
  apply List.map_congr_left
  intro r hr
  simp only [List.mem_range] at hr
  obtain ⟨a1, a2⟩ := invKey_spec h r hr
  obtain ⟨b1, b2⟩ := invKey_spec h' r hr
  exact h'.inj _ _ a1 b1 (by rw [← e _ a1, a2, b2])

theorem period (hk : 3 ≤ k) : Lt k (4 * k) = Lt k 0 := by
  unfold Lt
  apply listOfKey_congr (goodKey_toN k _ (good_keyAt k hk _)) (goodKey_toN k _ (good_keyAt k hk _))
  intro v hv
  unfold toN keyAt
  rw [show 4 * k % 4 = 0 by omega, show 4 * k / 4 = k by omega, shn_k k hk _ (dec_val k v hv)]
  simp

lemma idx_Lt (hk : 3 ≤ k) (t : ℕ) (x : Vx) (hx : Val (k : ℤ) x) :
    (Lt k t).idxOf (enc k x) = (keyAt k t x).toNat := by
  unfold Lt
  rw [listOfKey_idxOf (goodKey_toN k _ (good_keyAt k hk t)) _ (enc_lt k x hx)]
  unfold toN; rw [dec_enc k x hx]

theorem distinct (hk : 3 ≤ k) (P : ℕ) (hP0 : 0 < P) (hP : P < 4 * k) : Lt k P ≠ Lt k 0 := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  intro hEq
  have key : ∀ x, Val (k : ℤ) x → (keyAt k P x).toNat = (keyAt k 0 x).toNat := by
    intro x hx; rw [← idx_Lt k hk P x hx, ← idx_Lt k hk 0 x hx, hEq]
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ P = 4 * m + r := ⟨P / 4, P % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e1 : (4 * m + r) / 4 = m := by omega
  have e2 : (4 * m + r) % 4 = r := by omega
  have hf := key .f (show Val (k : ℤ) Vx.f from trivial)
  have hA0 := key (.A 0) (by simp only [Val]; omega)
  have hA1 := key (.A 1) (by simp only [Val]; omega)
  simp only [keyAt, e1, e2, Nat.zero_mod, Nat.zero_div, Function.iterate_zero, id] at hf hA0 hA1
  rw [shn_eq k hk m _ (show Val (k : ℤ) Vx.f from trivial)] at hf
  rw [shn_eq k hk m (.A 0) (by simp only [Val]; omega)] at hA0
  rw [shn_eq k hk m (.A 1) (by simp only [Val]; omega)] at hA1
  have hm : m < k := by omega
  have hmod : (m : ℤ) % k = m := Int.emod_eq_of_lt (by omega) (by omega)
  interval_cases r
  · simp only [base, shm, SE, zero_add, hmod] at hA0
    have hm0 : m ≠ 0 := by omega
    have := r1.spec (k : ℤ) m
    have := r1.spec (k : ℤ) 0
    omega
  · simp only [base, shm, SE, RE] at hf; omega
  · simp only [base, shm, SE, SO, zero_add, hmod] at hA0 hA1
    have := rm1.spec (k : ℤ) m
    have := r1.spec (k : ℤ) 0
    have h1 : ((1 : ℤ) + m) % k = 1 + m ∨ ((1 : ℤ) + m) % k = 0 := by
      rcases Nat.lt_or_ge (m + 1) k with h | h
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; rw [show (1 : ℤ) + m = k by omega, Int.emod_self]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, add_zero] at hA1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hA1
      have := rm1.spec (k : ℤ) 1
      have := r1.spec (k : ℤ) 1
      omega
    · omega
  · simp only [base, shm, SE, RO] at hf; omega

/-! ### Cocomparability, permutation, connectivity -/

theorem cocomp_L0 (hk : 3 ≤ k) : Cocomp (Ek k) (Lt k 0) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have gk := goodKey_toN k _ (good_keyAt k hk 0)
  have hlen : (Lt k 0).length = nV k := listOfKey_length _ _
  intro i j l hij hjl h
  have get : ∀ p : Fin (Lt k 0).length, (Lt k 0)[p] < nV k ∧
      toN k (keyAt k 0) (Lt k 0)[p] = p.val := by
    intro p
    have hp : p.val < nV k := by rw [← hlen]; exact p.isLt
    have e : (Lt k 0)[p] = invKey (nV k) (toN k (keyAt k 0)) p.val := by
      rw [Fin.getElem_fin]; exact listOfKey_get _ _ _ _
    rw [e]; exact invKey_spec gk _ hp
  obtain ⟨hi1, hi2⟩ := get i
  obtain ⟨hj1, hj2⟩ := get j
  obtain ⟨hl1, hl2⟩ := get l
  rw [adj_Ek k _ _ hi1 hl1] at h
  rw [adj_Ek k _ _ hi1 hj1, adj_Ek k _ _ hj1 hl1]
  have vi := dec_val k _ hi1
  have vj := dec_val k _ hj1
  have vl := dec_val k _ hl1
  have pi := (good_keyAt k hk 0).1 _ vi
  have pj := (good_keyAt k hk 0).1 _ vj
  have pl := (good_keyAt k hk 0).1 _ vl
  simp only [toN] at hi2 hj2 hl2
  simp only [keyAt, Nat.zero_mod, Nat.zero_div, Function.iterate_zero, id, base] at hi2 hj2 hl2 pi pj pl
  have hij' : (i : ℕ) < j := hij
  have hjl' : (j : ℕ) < l := hjl
  exact cocomp_SE _ hk' _ _ _ vi vj vl (by omega) (by omega) h

theorem perm_L0 (hk : 3 ≤ k) : (Lt k 0).Perm (List.range (nV k)) := by
  have gk := goodKey_toN k _ (good_keyAt k hk 0)
  unfold Lt
  rw [List.perm_ext_iff_of_nodup (listOfKey_nodup gk) List.nodup_range]
  intro x
  rw [List.mem_range]
  exact listOfKey_mem gk x

theorem connected (hk : 3 ≤ k) : (G (Ek k) (nV k)).Connected := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hn : 4 * k + 1 < nV k := by unfold nV; omega
  let gv : Fin (nV k) := ⟨4 * k + 1, hn⟩
  have adjG : ∀ (x y : Vx) (hx : Val (k : ℤ) x) (hy : Val (k : ℤ) y), ad (k : ℤ) x y = true →
      (G (Ek k) (nV k)).Adj ⟨enc k x, enc_lt k x hx⟩ ⟨enc k y, enc_lt k y hy⟩ := by
    intro x y hx hy h
    simp only [G, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro e
      have : x = y := by
        rw [← dec_enc k x hx, ← dec_enc k y hy]; exact congrArg (fun v : Fin (nV k) => dec k v.val) e
      subst this; rw [ad_irrefl] at h; exact absurd h (by simp)
    · rw [adj_Ek k _ _ (enc_lt k x hx) (enc_lt k y hy), dec_enc k x hx, dec_enc k y hy]; exact h
  have reach : ∀ v : Fin (nV k), (G (Ek k) (nV k)).Reachable v gv := by
    intro v
    have hv := dec_val k v.val v.isLt
    have hve : v = ⟨enc k (dec k v.val), enc_lt k _ hv⟩ := Fin.ext (enc_dec k v.val v.isLt).symm
    have hg : gv = ⟨enc k .g, enc_lt k .g (show Val (k : ℤ) Vx.g from trivial)⟩ := rfl
    rw [hve, hg]
    generalize dec k v.val = x at hv
    cases x with
    | A i => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | B i => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | C i =>
      have hb : Val (k : ℤ) (.B i) := hv
      exact (adjG (.C i) (.B i) hv hb (by simp [ad])).reachable.trans
        (adjG (.B i) .g hb (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | D i =>
      have hb : Val (k : ℤ) (.B i) := hv
      exact (adjG (.D i) (.B i) hv hb (by simp [ad])).reachable.trans
        (adjG (.B i) .g hb (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | f => exact (adjG _ _ hv (show Val (k : ℤ) Vx.g from trivial) (by simp [ad])).reachable
    | g => rfl
  haveI : Nonempty (Fin (nV k)) := ⟨gv⟩
  exact SimpleGraph.Connected.mk fun u v => (reach u).trans (reach v).symm

end Glue

/-! ## Main theorem -/

/-- For every `k ≥ 3`, `G_k` is a connected cocomparability graph on `4k+2` vertices (with a
cocomparability ordering `S(1/4)` of all its vertices), and the LexBFS⁺ sweeps starting from
`S(1/4)` return to it after exactly `4k` steps and not before. -/
theorem lexcycle_family (k : ℕ) (hk : 3 ≤ k) :
    (G (Ek k) (nV k)).Connected ∧
    (Cocomp (Ek k) (Lt k 0) ∧ (Lt k 0).Perm (List.range (nV k))) ∧
    (lexPlus (Ek k) (nV k))^[4 * k] (Lt k 0) = Lt k 0 ∧
    ∀ P, 0 < P → P < 4 * k → (lexPlus (Ek k) (nV k))^[P] (Lt k 0) ≠ Lt k 0 := by
  refine ⟨connected k hk, ⟨cocomp_L0 k hk, perm_L0 k hk⟩, ?_, ?_⟩
  · rw [iter_Lt k hk, period k hk]
  · intro P hP0 hP
    rw [iter_Lt k hk]
    exact distinct k hk P hP0 hP

/-- No constant bounds LexCycle on connected cocomparability graphs: for every `N` there is a
connected cocomparability graph and a cocomparability ordering whose LexBFS⁺ sweep sequence is
periodic with least period larger than `N`. -/
theorem lexcycle_unbounded (N : ℕ) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ) (L : ℕ),
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧ N < L ∧
      (lexPlus E n)^[L] σ = σ ∧ ∀ P, 0 < P → P < L → (lexPlus E n)^[P] σ ≠ σ := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := lexcycle_family (N + 3) (by omega)
  exact ⟨_, _, _, 4 * (N + 3), h1, h2, h3, by omega, h4, h5⟩

end CocompLex

#print axioms CocompLex.lexcycle_family
#print axioms CocompLex.lexcycle_unbounded
