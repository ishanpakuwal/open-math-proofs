import BP.Part1

/-!
# Part 1 from the definition: every `B(π) > 1` is a Parry number

Fix digits `e`. With `t` the last point, the points are `X β e N i t = V β e i (N-i) t`.
At `β = B(π)` a limit `t*` of realisations satisfies the weak system. The strict system has
no solution at `β` (it would persist slightly below `β`). So some constraint of each kind is
tight. Following equal points forward then gives either a point equal to 1 (and Lemma 1
applies) or two periodic tails whose words coincide (a contradiction).
-/

namespace BP
open Filter Topology

noncomputable def X (β : ℝ) (e : ℕ → ℕ) (N i : ℕ) (t : ℝ) : ℝ := V β e i (N - i) t

lemma X_last (β : ℝ) (e : ℕ → ℕ) (N : ℕ) (t : ℝ) : X β e N N t = t := by simp [X, V_zero]

lemma X_step (β : ℝ) (e : ℕ → ℕ) {N i : ℕ} (hi : i < N) (t : ℝ) :
    X β e N i t = ((e i : ℝ) + X β e N (i + 1) t) / β := by
  unfold X; rw [show N - i = (N - (i + 1)) + 1 by omega, V_succ]

lemma X_aff {β : ℝ} (hβ : 0 < β) (e : ℕ → ℕ) (N i : ℕ) (t : ℝ) :
    X β e N i t = X β e N i 0 + t / β ^ (N - i) := V_affine hβ e _ _ t

lemma X_nonneg {β : ℝ} (hβ : 0 < β) (e : ℕ → ℕ) (N i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ X β e N i t := V_nonneg hβ e _ _ ht

lemma V_tendsto {α : Type*} {l : Filter α} (e : ℕ → ℕ) {bf tf : α → ℝ} {β t : ℝ}
    (hb : Tendsto bf l (𝓝 β)) (ht : Tendsto tf l (𝓝 t)) (hβ : β ≠ 0) :
    ∀ len s, Tendsto (fun a => V (bf a) e s len (tf a)) l (𝓝 (V β e s len t)) := by
  intro len
  induction len with
  | zero => intro s; simpa [V_zero] using ht
  | succ len ih =>
    intro s
    simp only [V_succ]
    exact (tendsto_const_nhds.add (ih (s + 1))).div hb hβ

lemma X_tendsto {α : Type*} {l : Filter α} (e : ℕ → ℕ) (N i : ℕ) {bf tf : α → ℝ} {β t : ℝ}
    (hb : Tendsto bf l (𝓝 β)) (ht : Tendsto tf l (𝓝 t)) (hβ : β ≠ 0) :
    Tendsto (fun a => X (bf a) e N i (tf a)) l (𝓝 (X β e N i t)) :=
  V_tendsto e hb ht hβ _ _

/-- The points of a realisation, written from its digits and its last point. -/
lemma orb_eq_X {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) {N : ℕ} (e : ℕ → ℕ)
    (he : ∀ i < N, e i = dig β (orb β x i)) :
    ∀ i ≤ N, orb β x i = X β e N i (orb β x N) := by
  intro i hi
  rw [V_orbit hβ hx (N - i) i, show i + (N - i) = N by omega]
  exact V_congr β _ _ _ _ _ _ (fun s hs => (he (i + s) (by omega)).symm)

lemma V_zero_digits (β : ℝ) : ∀ len s, V β (fun _ => 0) s len 0 = 0 := by
  intro len
  induction len with
  | zero => intro s; rfl
  | succ l ih => intro s; rw [V_succ, ih]; simp

/-- The strict system. -/
def SS {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (β : ℝ) (e : ℕ → ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ (∀ i : Fin (N + 1), X β e N i t < 1) ∧
    ∀ i j : Fin (N + 1), π i < π j → X β e N i t < X β e N j t

lemma allowed_of_SS {N : ℕ} {π : Equiv.Perm (Fin (N + 1))} {β : ℝ} (hβ : 0 < β) {e : ℕ → ℕ}
    {t : ℝ} (h : SS π β e t) : Allowed β π := by
  obtain ⟨ht, h1, h2⟩ := h
  have hlt : ∀ k ≤ N, V β e k (N - k) t < 1 := fun k hk => h1 ⟨k, by omega⟩
  have horb := window_orbit hβ e N ht hlt
  refine ⟨V β e 0 N t, V_nonneg hβ _ _ _ ht, by simpa using hlt 0 (by omega), fun i j => ?_⟩
  rw [horb i (by omega), horb j (by omega)]
  change X β e N i t < X β e N j t ↔ _
  constructor
  · intro hx
    by_contra hc; push Not at hc
    rcases lt_or_eq_of_le hc with h | h
    · exact absurd (h2 j i h) (not_lt.2 hx.le)
    · rw [π.injective h] at hx; exact lt_irrefl _ hx
  · exact h2 i j

/-! ## Periodic words -/

/-- The cyclic successor on `[a, N)`. -/
def cyc (a N : ℕ) (i : ℕ) : ℕ := if i + 1 = N then a else i + 1

lemma cyc_iter_lt {a N : ℕ} (k : ℕ) (hk : a + k < N) : (cyc a N)^[k] a = a + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]; unfold cyc; rw [if_neg (by omega)]; ring

lemma cyc_iter_period {a N : ℕ} (ha : a < N) : (cyc a N)^[N - a] a = a := by
  obtain ⟨k, hk⟩ : ∃ k, N - a = k + 1 := ⟨N - a - 1, by omega⟩
  rw [hk, Function.iterate_succ_apply', cyc_iter_lt k (by omega)]
  unfold cyc; rw [if_pos (by omega)]

lemma cyc_iter_mem {a N : ℕ} (ha : a < N) (k : ℕ) : a ≤ (cyc a N)^[k] a ∧ (cyc a N)^[k] a < N := by
  induction k with
  | zero => exact ⟨le_rfl, ha⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (cyc a N)^[k] a = m at ih ⊢
    unfold cyc; split_ifs <;> omega

lemma cyc_iter_add {a N : ℕ} (ha : a < N) (k : ℕ) :
    (cyc a N)^[(N - a) + k] a = (cyc a N)^[k] a := by
  rw [add_comm, Function.iterate_add_apply, cyc_iter_period ha]

/-- The periodic word `(e_a … e_{N-1})^∞`. -/
def pw (e : ℕ → ℕ) (a N : ℕ) (k : ℕ) : ℕ := e ((cyc a N)^[k] a)

section tv
variable {β : ℝ} (hβ : 1 < β) {f : ℕ → ℕ} {M : ℕ} (hM : ∀ k, f k ≤ M)
include hβ hM

lemma tval_split : ∀ len j, tval β f j = V β f j len (tval β f (j + len)) := by
  intro len
  induction len with
  | zero => intro j; simp [V_zero]
  | succ len ih =>
    intro j
    rw [V_succ, tval_rec hβ hM j, ih (j + 1), show j + 1 + len = j + (len + 1) by omega]

end tv

lemma fix_unique {β : ℝ} (hβ : 1 < β) (e : ℕ → ℕ) {s q : ℕ} (hq : 0 < q) {u v : ℝ}
    (hu : V β e s q u = u) (hv : V β e s q v = v) : u = v := by
  have hβ0 : 0 < β := by linarith
  rw [V_affine hβ0] at hu hv
  have hp : 1 < β ^ q := one_lt_pow₀ hβ hq.ne'
  have hd : u - v = (u - v) / β ^ q := by rw [sub_div]; linarith
  rw [eq_div_iff (by linarith)] at hd
  have : (u - v) * (β ^ q - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

lemma fix_sub {β : ℝ} (hβ : 1 < β) (e : ℕ → ℕ) {s q : ℕ} (hq : 0 < q) {u : ℝ}
    (hu : V β e s q u = u) (v : ℝ) : V β e s q v - v = (u - v) * (1 - 1 / β ^ q) := by
  have hβ0 : 0 < β := by linarith
  rw [V_affine hβ0] at hu ⊢
  have hp : 0 < β ^ q := pow_pos hβ0 q
  field_simp
  field_simp at hu
  linarith

/-- The value of the periodic word is the fixed point of its block. -/
lemma tval_pw {β : ℝ} (hβ : 1 < β) (e : ℕ → ℕ) {a N K : ℕ} (ha : a < N) (hK : ∀ i, e i ≤ K) :
    V β e a (N - a) (tval β (pw e a N) 0) = tval β (pw e a N) 0 := by
  have hM : ∀ k, pw e a N k ≤ K := fun k => hK _
  have h1 := tval_split hβ hM (N - a) 0
  have h2 : tval β (pw e a N) (0 + (N - a)) = tval β (pw e a N) 0 := by
    unfold tval; congr 1; ext k; congr 2; unfold pw
    rw [zero_add, cyc_iter_add ha, zero_add]
  rw [h2] at h1
  have h3 : V β (pw e a N) 0 (N - a) (tval β (pw e a N) 0) = V β e a (N - a) (tval β (pw e a N) 0) :=
    V_congr β _ _ _ _ _ _ (fun t ht => by unfold pw; rw [zero_add, cyc_iter_lt t (by omega)])
  rw [← h3]; exact h1.symm

/-! ## Part 1 -/

theorem B_parry_direct {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (hB : 1 < Bplus π) :
    IsParry (Bplus π) := by
  classical
  set β := Bplus π with hβdef
  have hβ0 : 0 < β := by linarith
  set S := {b : ℝ | 1 < b ∧ Allowed b π} with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : Bplus π = 0 := by unfold Bplus; rw [← hS, h, Real.sInf_empty]
    linarith
  have hbdd : BddBelow S := ⟨1, fun b hb => hb.1.le⟩
  have no_below : ∀ b, 1 < b → b < β → ¬ Allowed b π := by
    intro b hb1 hbβ hb
    have : β ≤ b := csInf_le hbdd ⟨hb1, hb⟩
    linarith
  -- the strict system has no solution at β
  have openness : ∀ e t, ¬ SS π β e t := by
    intro e t ⟨ht, h1, h2⟩
    have hc : ∀ i, Tendsto (fun b => X b e N i t) (𝓝 β) (𝓝 (X β e N i t)) :=
      fun i => X_tendsto e N i tendsto_id tendsto_const_nhds hβ0.ne'
    have ev : ∀ᶠ b in 𝓝 β, 1 < b ∧ (∀ i : Fin (N + 1), X b e N i t < 1) ∧
        ∀ i j : Fin (N + 1), π i < π j → X b e N i t < X b e N j t := by
      refine (lt_mem_nhds hB).and ((eventually_all.2 fun i => ?_).and
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
      · exact (hc i).eventually (gt_mem_nhds (h1 i))
      · by_cases hij : π i < π j
        · have := ((hc j).sub (hc i)).eventually (lt_mem_nhds (sub_pos.2 (h2 i j hij)))
          exact this.mono fun b hb _ => sub_pos.1 hb
        · exact Eventually.of_forall fun b h => absurd h hij
    obtain ⟨b, hbβ, hb1, hb2, hb3⟩ := ev.exists_lt
    exact no_below b hb1 hbβ (allowed_of_SS (by linarith) ⟨ht, hb2, hb3⟩)
  -- realisations approaching β
  obtain ⟨u, hu_anti, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose x hx0 hx1 hxπ using fun m => (hu_mem m).2
  set K := ⌊u 0⌋₊ with hK
  have hdig : ∀ m i, dig (u m) (orb (u m) (x m) i) ≤ K := by
    intro m i
    apply Nat.floor_le_floor
    have h1 := orb_lt_one (β := u m) (hx1 m) i
    have h0 := orb_nonneg (β := u m) (hx0 m) i
    have hum : u m ≤ u 0 := hu_anti (Nat.zero_le m)
    have hu1 : 0 < u m := by linarith [(hu_mem m).1]
    nlinarith
  let E : ℕ → (Fin N → Fin (K + 1)) := fun m i =>
    ⟨dig (u m) (orb (u m) (x m) i), Nat.lt_succ_of_le (hdig m i)⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber E
  have hfreq : ∃ᶠ m in atTop, E m = y :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hy)
  obtain ⟨φ, hφ, hφy⟩ := extraction_of_frequently_atTop hfreq
  have htI : ∀ k, orb (u (φ k)) (x (φ k)) N ∈ Set.Icc (0 : ℝ) 1 :=
    fun k => ⟨orb_nonneg (hx0 _) N, (orb_lt_one (hx1 _) N).le⟩
  obtain ⟨ts, htsI, ψ, hψ, hψlim⟩ := isCompact_Icc.tendsto_subseq htI
  set e : ℕ → ℕ := fun i => if h : i < N then (y ⟨i, h⟩ : ℕ) else 0 with he
  have heK : ∀ i, e i ≤ K := by
    intro i; simp only [he]; split_ifs
    · exact Nat.lt_succ_iff.1 (y _).2
    · exact Nat.zero_le _
  set b : ℕ → ℝ := fun k => u (φ (ψ k)) with hbk
  set t : ℕ → ℝ := fun k => orb (u (φ (ψ k))) (x (φ (ψ k))) N with htk
  have hb_lim : Tendsto b atTop (𝓝 β) := hu_lim.comp (hφ.comp hψ).tendsto_atTop
  have ht_lim : Tendsto t atTop (𝓝 ts) := hψlim
  have hb1 : ∀ k, 1 < b k := fun k => (hu_mem _).1
  -- the realisations in terms of e and t
  have hreal : ∀ k, ∀ i ≤ N, orb (b k) (x (φ (ψ k))) i = X (b k) e N i (t k) := by
    intro k
    apply orb_eq_X (by linarith [hb1 k]) (hx0 _) e
    intro i hi
    have := congrFun (hφy (ψ k)) ⟨i, hi⟩
    simp only [E, Fin.ext_iff] at this
    simp only [he, dif_pos hi]; exact this.symm
  have hSSk : ∀ k, SS π (b k) e (t k) := by
    intro k
    refine ⟨orb_nonneg (hx0 _) N, fun i => ?_, fun i j hij => ?_⟩
    · rw [← hreal k i (by omega)]; exact orb_lt_one (hx1 _) _
    · rw [← hreal k i (by omega), ← hreal k j (by omega)]; exact (hxπ _ i j).2 hij
  -- ranks as a function on ℕ
  let P : ℕ → ℕ := fun i => if h : i ≤ N then (π ⟨i, by omega⟩ : ℕ) else 0
  have hP : ∀ (i j : Fin (N + 1)), (π i < π j ↔ P i < P j) := by
    intro i j
    simp only [P, dif_pos (Nat.lt_succ_iff.1 i.2), dif_pos (Nat.lt_succ_iff.1 j.2)]
    rfl
  have hSSP : ∀ k, ∀ i j, i ≤ N → j ≤ N → P i < P j → X (b k) e N i (t k) < X (b k) e N j (t k) := by
    intro k i j hi hj hij
    have := (hSSk k).2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ ((hP _ _).2 hij)
    simpa using this
  -- combinatorial consequence (from one realisation)
  have comb : ∀ i j, i < N → j < N → P i < P j → e i = e j → P (i + 1) < P (j + 1) := by
    intro i j hi hj hij heq
    have hlt := hSSP 0 i j hi.le hj.le hij
    rw [X_step _ _ hi, X_step _ _ hj, heq] at hlt
    have hlt' : X (b 0) e N (i + 1) (t 0) < X (b 0) e N (j + 1) (t 0) := by
      have := hb1 0
      have := (div_lt_div_iff_of_pos_right (by linarith : (0 : ℝ) < b 0)).1 hlt
      linarith
    by_contra hc; push Not at hc
    rcases lt_or_eq_of_le hc with h | h
    · exact absurd (hSSP 0 (j + 1) (i + 1) (by omega) (by omega) h) (not_lt.2 hlt'.le)
    · have : i + 1 = j + 1 := by
        have h' : (⟨j + 1, by omega⟩ : Fin (N + 1)) = ⟨i + 1, by omega⟩ := by
          apply π.injective; apply Fin.ext
          simp only [P, dif_pos (show j + 1 ≤ N by omega), dif_pos (show i + 1 ≤ N by omega)] at h
          exact h
        simp only [Fin.mk.injEq] at h'; omega
      rw [this] at hlt'; exact lt_irrefl _ hlt'
  -- the weak system at β
  set Y : ℕ → ℝ := fun i => X β e N i ts with hY
  have hts0 : 0 ≤ ts := htsI.1
  have hYlim : ∀ i, Tendsto (fun k => X (b k) e N i (t k)) atTop (𝓝 (Y i)) :=
    fun i => X_tendsto e N i hb_lim ht_lim hβ0.ne'
  have W1 : ∀ i ≤ N, Y i ≤ 1 :=
    fun i hi => le_of_tendsto' (hYlim i) fun k => ((hSSk k).2.1 ⟨i, by omega⟩).le
  have W2 : ∀ i j, i ≤ N → j ≤ N → P i < P j → Y i ≤ Y j := fun i j hi hj hij =>
    le_of_tendsto_of_tendsto' (hYlim i) (hYlim j) fun k => (hSSP k i j hi hj hij).le
  have Y0 : ∀ i, 0 ≤ Y i := fun i => X_nonneg hβ0 e N i hts0
  have YN : Y N = ts := X_last _ _ _ _
  have Ystep : ∀ i < N, β * Y i = e i + Y (i + 1) := by
    intro i hi; simp only [hY]; rw [X_step _ _ hi]; field_simp
  have hYcont : ∀ i, Continuous (fun s => X β e N i s) := by
    intro i
    have : (fun s => X β e N i s) = fun s => X β e N i 0 + s / β ^ (N - i) := by
      funext s; exact X_aff hβ0 e N i s
    rw [this]; fun_prop
  -- slopes
  have slope : ∀ i s s', s < s' → X β e N i s' - X β e N i s = (s' - s) / β ^ (N - i) := by
    intro i s s' _; rw [X_aff hβ0 e N i s, X_aff hβ0 e N i s']; ring
  have slope_lt : ∀ i j, i < j → j ≤ N → ∀ s s', s < s' →
      X β e N i s' - X β e N i s < X β e N j s' - X β e N j s := by
    intro i j hij hj s s' hss
    rw [slope i s s' hss, slope j s s' hss]
    apply div_lt_div_of_pos_left (by linarith) (pow_pos hβ0 _)
    exact pow_lt_pow_right₀ hB (by omega)
  have slope_pos : ∀ i s s', s < s' → X β e N i s < X β e N i s' := by
    intro i s s' hss
    have := slope i s s' hss
    have : 0 < (s' - s) / β ^ (N - i) := div_pos (by linarith) (pow_pos hβ0 _)
    linarith
  have hN1 : ∀ k : Fin (N + 1), (k : ℕ) ≤ N := fun k => Nat.lt_succ_iff.1 k.2
  -- Step 1: an upper constraint is tight
  have step1 : (∃ k ≤ N, Y k = 1) ∨ ∃ i j, j < i ∧ i ≤ N ∧ P i < P j ∧ Y i = Y j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hu1 : ∀ k ≤ N, Y k < 1 := fun k hk => lt_of_le_of_ne (W1 k hk) (h1 k hk)
    have hu2 : ∀ i j, j < i → i ≤ N → P i < P j → Y i < Y j := fun i j hji hi hij =>
      lt_of_le_of_ne (W2 i j hi (by omega) hij) (h2 i j hji hi hij)
    have ev : ∀ᶠ s in 𝓝 ts, (∀ k : Fin (N + 1), X β e N k s < 1) ∧
        ∀ i j : Fin (N + 1), (j : ℕ) < i → P i < P j → X β e N i s < X β e N j s := by
      refine (eventually_all.2 fun k => ?_).and
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      · exact ((hYcont k).tendsto ts).eventually (gt_mem_nhds (hu1 k (hN1 k)))
      · by_cases hij : (j : ℕ) < i ∧ P i < P j
        · have := (((hYcont j).sub (hYcont i)).tendsto ts).eventually
            (lt_mem_nhds (sub_pos.2 (hu2 i j hij.1 (hN1 i) hij.2)))
          exact this.mono fun s hs _ _ => sub_pos.1 hs
        · exact Eventually.of_forall fun s h h' => absurd ⟨h, h'⟩ hij
    obtain ⟨s, hs, hs1, hs2⟩ := ev.exists_gt
    apply openness e s
    refine ⟨by linarith, hs1, fun i j hij => ?_⟩
    have hij' := (hP i j).1 hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · have h3 := slope_lt i j h (hN1 j) ts s hs
      have h4 := W2 i j (hN1 i) (hN1 j) hij'
      simp only [hY] at h4
      linarith
    · exact absurd hij (by rw [Fin.ext h]; exact lt_irrefl _)
    · exact hs2 i j h hij'
  -- Step 2: the last point is 0 or a lower constraint is tight
  have step2 : ts = 0 ∨ ∃ i j, i < j ∧ j ≤ N ∧ P i < P j ∧ Y i = Y j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h2⟩ := hcon
    have hts : 0 < ts := lt_of_le_of_ne hts0 (Ne.symm h0)
    have hl2 : ∀ i j, i < j → j ≤ N → P i < P j → Y i < Y j := fun i j hij hj hp =>
      lt_of_le_of_ne (W2 i j (by omega) hj hp) (h2 i j hij hj hp)
    have ev : ∀ᶠ s in 𝓝 ts, 0 < s ∧
        ∀ i j : Fin (N + 1), (i : ℕ) < j → P i < P j → X β e N i s < X β e N j s := by
      refine (lt_mem_nhds hts).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      by_cases hij : (i : ℕ) < j ∧ P i < P j
      · have := (((hYcont j).sub (hYcont i)).tendsto ts).eventually
          (lt_mem_nhds (sub_pos.2 (hl2 i j hij.1 (hN1 j) hij.2)))
        exact this.mono fun s hs _ _ => sub_pos.1 hs
      · exact Eventually.of_forall fun s h h' => absurd ⟨h, h'⟩ hij
    obtain ⟨s, hs, hs0, hs2⟩ := ev.exists_lt
    apply openness e s
    refine ⟨hs0.le, fun k => ?_, fun i j hij => ?_⟩
    · have h3 := slope_pos k s ts hs
      have h4 := W1 k (hN1 k)
      simp only [hY] at h4
      linarith
    · have hij' := (hP i j).1 hij
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · exact hs2 i j h hij'
      · exact absurd hij (by rw [Fin.ext h]; exact lt_irrefl _)
      · have h3 := slope_lt j i h (hN1 i) s ts hs
        have h4 := W2 i j (hN1 i) (hN1 j) hij'
        simp only [hY] at h4
        linarith
  -- a zero point forces zeros afterwards
  have zprop : ∀ d z, N - z = d → z ≤ N → Y z = 0 → ts = 0 ∧ ∀ i, z ≤ i → i < N → e i = 0 := by
    intro d
    induction d with
    | zero =>
      intro z hd hz hz0
      have : z = N := by omega
      subst this
      exact ⟨by rw [← YN]; exact hz0, fun i h1 h2 => by omega⟩
    | succ d ih =>
      intro z hd hz hz0
      have hs := Ystep z (by omega)
      rw [hz0, mul_zero] at hs
      have hc : (0 : ℝ) ≤ e z := Nat.cast_nonneg _
      have h1 : Y (z + 1) = 0 := by linarith [Y0 (z + 1)]
      have h2 : e z = 0 := by
        have : (e z : ℝ) = 0 := by linarith [Y0 (z + 1)]
        exact_mod_cast this
      obtain ⟨a1, a2⟩ := ih (z + 1) (by omega) (by omega) h1
      refine ⟨a1, fun i hi1 hi2 => ?_⟩
      rcases eq_or_lt_of_le hi1 with h | h
      · rw [← h]; exact h2
      · exact a2 i (by omega) hi2
  -- following two equal points forward
  have chain : ∀ (R : ℕ → ℕ → Prop), (∀ i j, i < N → j < N → R i j → e i = e j → R (i + 1) (j + 1)) →
      ∀ d p q, N - q = d → p < q → q ≤ N → R p q → Y p = Y q →
      ((∃ k ≤ N, Y k = 1) ∧ ts = 0) ∨ ∃ a < N, Y a = ts ∧ R a N := by
    intro R hR d
    induction d with
    | zero =>
      intro p q hd hpq hq hr hy
      have : q = N := by omega
      subst this
      exact Or.inr ⟨p, hpq, by rw [hy, YN], hr⟩
    | succ d ih =>
      intro p q hd hpq hq hr hy
      have hqN : q < N := by omega
      have a1 := Ystep p (by omega)
      have a2 := Ystep q hqN
      rw [hy] at a1
      by_cases heq : e p = e q
      · have hy' : Y (p + 1) = Y (q + 1) := by rw [heq] at a1; linarith
        exact ih (p + 1) (q + 1) (by omega) (by omega) (by omega)
          (hR p q (by omega) hqN hr heq) hy'
      · left
        rcases lt_or_gt_of_ne heq with h | h
        · have h' : (e p : ℝ) + 1 ≤ e q := by exact_mod_cast h
          have hp1 : Y (p + 1) = 1 :=
            le_antisymm (W1 _ (by omega)) (by linarith [Y0 (q + 1)])
          have hq1 : Y (q + 1) = 0 := by linarith [W1 (p + 1) (by omega), Y0 (q + 1)]
          exact ⟨⟨p + 1, by omega, hp1⟩, (zprop _ (q + 1) rfl (by omega) hq1).1⟩
        · have h' : (e q : ℝ) + 1 ≤ e p := by exact_mod_cast h
          have hq1 : Y (q + 1) = 1 :=
            le_antisymm (W1 _ (by omega)) (by linarith [Y0 (p + 1)])
          have hp1 : Y (p + 1) = 0 := by linarith [W1 (q + 1) (by omega), Y0 (p + 1)]
          exact ⟨⟨q + 1, by omega, hq1⟩, (zprop _ (p + 1) rfl (by omega) hp1).1⟩
  have S1 : (∃ k ≤ N, Y k = 1) ∨ ∃ c < N, Y c = ts ∧ P N < P c := by
    rcases step1 with h | ⟨i, j, hji, hi, hij, hy⟩
    · exact Or.inl h
    · rcases chain (fun p q => P q < P p)
        (fun i j hi hj hr he' => comb j i hj hi hr he'.symm) _ j i rfl hji hi hij hy.symm with
        h | ⟨c, hc, hyc, hr⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨c, hc, hyc, hr⟩
  have S2 : ts = 0 ∨ ∃ a < N, Y a = ts ∧ P a < P N := by
    rcases step2 with h | ⟨i, j, hij, hj, hp, hy⟩
    · exact Or.inl h
    · rcases chain (fun p q => P p < P q) (fun i j hi hj hr he' => comb i j hi hj hr he')
        _ i j rfl hij hj hp hy with h | ⟨a, ha, hya, hr⟩
      · exact Or.inl h.2
      · exact Or.inr ⟨a, ha, hya, hr⟩
  -- the periodic tail from a point equal to the last one
  have tail_pw : ∀ a < N, Y a = ts →
      tval β (pw e a N) 0 = ts ∧ ∀ r, tval β (pw e a N) r = Y ((cyc a N)^[r] a) := by
    intro a ha hya
    have hM : ∀ k, pw e a N k ≤ K := fun k => heK _
    have hfix : V β e a (N - a) ts = ts := hya
    have h0 : tval β (pw e a N) 0 = ts :=
      fix_unique hB e (by omega) (tval_pw hB e ha heK) hfix
    refine ⟨h0, fun r => ?_⟩
    induction r with
    | zero => rw [h0]; exact hya.symm
    | succ r ih =>
      have hrec := tval_rec hB hM r
      rw [ih] at hrec
      obtain ⟨hm1, hm2⟩ := cyc_iter_mem ha r
      set i := (cyc a N)^[r] a with hi
      have hst := Ystep i hm2
      have hpw : pw e a N r = e i := rfl
      rw [hpw] at hrec
      rw [Function.iterate_succ_apply', ← hi]
      have : tval β (pw e a N) (r + 1) = Y (i + 1) := by
        field_simp at hrec; linarith
      rw [this]; unfold cyc
      split_ifs with h
      · rw [h, YN, hya]
      · rfl
  by_cases hk : ∃ k ≤ N, Y k = 1
  · -- a point equals 1: Lemma 1
    obtain ⟨k, hkN, hk1⟩ := hk
    obtain ⟨T, q, hTK, hq, hTper, hT0, hTle⟩ : ∃ (T : ℕ → ℕ) (q : ℕ), (∀ r, T r ≤ K) ∧ 0 < q ∧
        (∀ r, T (r + q) = T r) ∧ tval β T 0 = ts ∧ ∀ r, tval β T r ≤ 1 := by
      rcases S2 with h0 | ⟨a, ha, hya, _⟩
      · refine ⟨fun _ => 0, 1, fun _ => Nat.zero_le _, one_pos, fun _ => rfl, ?_, fun r => ?_⟩
        · simp [tval, h0]
        · simp [tval]
      · obtain ⟨h0, hr⟩ := tail_pw a ha hya
        refine ⟨pw e a N, N - a, fun r => heK _, by omega, fun r => ?_, h0, fun r => ?_⟩
        · unfold pw; rw [add_comm, cyc_iter_add ha]
        · rw [hr]; exact W1 _ (cyc_iter_mem ha r).2.le
    let Wd : ℕ → ℕ := fun i => if i < N then e i else T (i - N)
    have hWK : ∀ i, Wd i ≤ K := by
      intro i; simp only [Wd]; split_ifs
      · exact heK i
      · exact hTK _
    have hWN : ∀ r, tval β Wd (N + r) = tval β T r := by
      intro r; unfold tval; congr 1; ext j
      simp only [Wd, if_neg (show ¬ (N + r + j < N) by omega)]
      congr 3; omega
    have hWi : ∀ i ≤ N, tval β Wd i = Y i := by
      intro i hi
      rw [tval_split hB hWK (N - i) i, show i + (N - i) = N by omega]
      have := hWN 0
      rw [add_zero] at this
      rw [this, hT0]
      exact V_congr β _ _ _ _ _ _ (fun s hs => by simp only [Wd, if_pos (show i + s < N by omega)])
    let f : ℕ → ℕ := fun j => Wd (k + j)
    have hf : ∀ j, tval β f j = tval β Wd (k + j) := by
      intro j; unfold tval; congr 1; ext m; simp only [f]; congr 3; omega
    apply parry_of_word hB f K N q (fun j => hWK _) hq
    · intro j hj
      simp only [f, Wd, if_neg (show ¬ (k + (j + q) < N) by omega),
        if_neg (show ¬ (k + j < N) by omega)]
      rw [show k + (j + q) - N = (k + j - N) + q by omega, hTper]
    · rw [hf, add_zero, hWi k hkN, hk1]
    · intro j
      rw [hf]
      by_cases hj : k + j ≤ N
      · rw [hWi _ hj]; exact W1 _ hj
      · rw [show k + j = N + (k + j - N) by omega, hWN]; exact hTle _
  · -- no point equals 1
    push Not at hk
    have hY1 : ∀ i ≤ N, Y i < 1 := fun i hi => lt_of_le_of_ne (W1 i hi) (hk i hi)
    obtain ⟨c, hc, hyc, hPc⟩ : ∃ c < N, Y c = ts ∧ P N < P c := by
      rcases S1 with ⟨k, hkN, hk1⟩ | h
      · exact absurd hk1 (hk k hkN)
      · exact h
    have hb0 : 1 < b 0 := hb1 0
    have hup := hSSP 0 N c le_rfl hc.le hPc
    rw [X_last] at hup
    rcases S2 with h0 | ⟨a, ha, hya, hPa⟩
    · -- the last point is 0: the block from c is all zeros
      have hz := (zprop _ c rfl hc.le (by rw [hyc, h0])).2
      have hV0 : X (b 0) e N c 0 = 0 := by
        have : X (b 0) e N c 0 = V (b 0) (fun _ => 0) c (N - c) 0 :=
          V_congr _ _ _ _ _ _ _ (fun s hs => hz (c + s) (by omega) (by omega))
        rw [this]; exact V_zero_digits _ _ _
      rw [X_aff (by linarith) e N c, hV0, zero_add] at hup
      have hpow : 1 ≤ (b 0) ^ (N - c) := one_le_pow₀ hb0.le
      have ht0 : 0 ≤ t 0 := (hSSk 0).1
      have : t 0 / (b 0) ^ (N - c) ≤ t 0 := div_le_self ht0 hpow
      linarith
    · -- two periodic tails through the same point have the same word
      have hlo := hSSP 0 a N ha.le le_rfl hPa
      rw [X_last] at hlo
      have follow : ∀ a' < N, Y a' = ts → ∀ k,
          orb β ts k = Y ((cyc a' N)^[k] a') ∧ dig β (orb β ts k) = e ((cyc a' N)^[k] a') := by
        intro a' ha' hya' k
        have horb : ∀ k, orb β ts k = Y ((cyc a' N)^[k] a') := by
          intro k
          induction k with
          | zero => exact hya'.symm
          | succ k ih =>
            rw [orb_succ, ih, Function.iterate_succ_apply']
            obtain ⟨_, hm2⟩ := cyc_iter_mem ha' k
            set i := (cyc a' N)^[k] a'
            unfold gT
            rw [show β * Y i = (e i : ℝ) + Y (i + 1) from Ystep i hm2, Int.fract_natCast_add,
              Int.fract_eq_self.2 ⟨Y0 _, hY1 _ (by omega)⟩]
            unfold cyc; split_ifs with h
            · rw [h, YN, hya']
            · rfl
        refine ⟨horb k, ?_⟩
        rw [horb k]
        obtain ⟨_, hm2⟩ := cyc_iter_mem ha' k
        set i := (cyc a' N)^[k] a'
        unfold dig
        rw [Ystep i hm2, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (Y0 _))]
        constructor
        · linarith [Y0 (i + 1)]
        · linarith [hY1 (i + 1) (by omega)]
      have hw : pw e a N = pw e c N := by
        funext k
        unfold pw
        rw [← (follow a ha hya k).2, ← (follow c hc hyc k).2]
      set F := tval (b 0) (pw e a N) 0
      have hFa : V (b 0) e a (N - a) F = F := tval_pw hb0 e ha heK
      have hFc : V (b 0) e c (N - c) F = F := by
        have := tval_pw hb0 e hc heK; rw [← hw] at this; exact this
      have s1 := fix_sub hb0 e (by omega : 0 < N - a) hFa (t 0)
      have s2 := fix_sub hb0 e (by omega : 0 < N - c) hFc (t 0)
      have p1 : 0 < 1 - 1 / (b 0) ^ (N - a) := by
        rw [sub_pos, div_lt_one (by positivity)]; exact one_lt_pow₀ hb0 (by omega)
      have p2 : 0 < 1 - 1 / (b 0) ^ (N - c) := by
        rw [sub_pos, div_lt_one (by positivity)]; exact one_lt_pow₀ hb0 (by omega)
      change V (b 0) e a (N - a) (t 0) < t 0 at hlo
      change t 0 < V (b 0) e c (N - c) (t 0) at hup
      have q1 : F < t 0 := by
        by_contra hcon; push Not at hcon
        have := mul_nonneg (sub_nonneg.2 hcon) p1.le
        linarith
      have q2 : t 0 < F := by
        by_contra hcon; push Not at hcon
        have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) p2.le
        linarith
      linarith

end BP
