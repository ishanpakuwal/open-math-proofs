import CU.Final
import CU.Basic

/-!
# The theorem for words and morphisms given as lists
-/

namespace CU
variable {β : Type*}

/-- The factor `w_i w_{i+1} … w_{i+n-1}` of an infinite word. -/
def seg (w : ℕ → Fin 3) (i n : ℕ) : List (Fin 3) := (List.range n).map (fun d => w (i + d))

@[simp] theorem seg_length (w : ℕ → Fin 3) (i n : ℕ) : (seg w i n).length = n := by simp [seg]

theorem seg_add (w : ℕ → Fin 3) (i m n : ℕ) : seg w i (m + n) = seg w i m ++ seg w (i + m) n := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro d _; simp [Nat.add_assoc]

theorem seg_succ (w : ℕ → Fin 3) (i n : ℕ) : seg w i (n + 1) = seg w i n ++ [w (i + n)] := by
  rw [seg_add]; simp [seg]

theorem seg_getElem (w : ℕ → Fin 3) (i n d : ℕ) (hd : d < (seg w i n).length) :
    (seg w i n)[d] = w (i + d) := by simp [seg]

section
variable (w : ℕ → Fin 3) (f : Fin 3 → List β)

def cc (n : ℕ) : ℕ := (F f (seg w 0 n)).length
def gg (y : ℕ) : Option β := (F f (seg w 0 (y+1)))[y]?

theorem F_prefix {m n : ℕ} (h : m ≤ n) : F f (seg w 0 m) <+: F f (seg w 0 n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seg_add, F_append]; exact List.prefix_append _ _

variable {w f}

theorem cc_ge (hne : ∀ x, f x ≠ []) (n : ℕ) : n ≤ cc w f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [cc, seg_succ, F_append, F_cons, F_nil, List.append_nil, List.length_append] at *
    have := List.length_pos_of_ne_nil (hne (w (0 + n))); omega

theorem gg_eq (hne : ∀ x, f x ≠ []) {n y : ℕ} (hy : y < cc w f n) :
    gg w f y = (F f (seg w 0 n))[y]? := by
  unfold gg
  have h1 : y < (F f (seg w 0 (y+1))).length := by have := cc_ge (w := w) hne (y+1); unfold cc at this; omega
  rcases le_total (y+1) n with hle | hle
  · obtain ⟨t, ht⟩ := F_prefix w f hle
    rw [← ht, List.getElem?_append_left h1]
  · obtain ⟨t, ht⟩ := F_prefix w f hle
    rw [← ht, List.getElem?_append_left hy]

theorem seg_image (i n : ℕ) : F f (seg w 0 (i + n)) = F f (seg w 0 i) ++ F f (seg w i n) := by
  rw [seg_add, F_append, zero_add]

theorem toH (hne : ∀ x, f x ≠ []) (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (S : Bool) (mo : ∀ wd, MustOcc S wd = true → Occ w wd)
    (hshort : ∀ i n, n ≤ 5 → SqFree (F f (seg w i n))) :
    H w (fun x => (f x).length) (fun x r => (f x)[r]?) (cc w f) (gg w f) where
  c0 := by simp [cc, seg]
  cs := by intro n; simp [cc, seg_succ]
  pos := fun x => List.length_pos_of_ne_nil (hne x)
  gc := by
    intro ℓ r hr
    have hlt : cc w f ℓ + r < cc w f (ℓ + 1) := by
      simp only [cc, seg_succ, F_append, F_cons, F_nil, List.append_nil, List.length_append, zero_add]
      omega
    rw [gg_eq hne hlt]
    simp only [cc, seg_succ, F_append, F_cons, F_nil, List.append_nil, zero_add]
    rw [List.getElem?_append_right (by omega)]; simp
  sq := hsf
  short := by
    intro i n P L hn hL h1 h2
    by_contra hh
    push Not at hh
    have hS := hshort i n hn
    set u := F f (seg w i n) with hu
    have hlen : (F f (seg w 0 (i+n))).length = cc w f i + u.length := by
      rw [seg_image]; simp [cc, hu]
    have hval : ∀ r, r < u.length → u[r]? = gg w f (cc w f i + r) := by
      intro r hr
      rw [gg_eq hne (n := i + n) (by simp only [cc] at *; omega), seg_image,
        List.getElem?_append_right (by simp [cc]), show cc w f i + r - (F f (seg w 0 i)).length = r by
          simp [cc]]
    have hul : P + 2 * L ≤ cc w f i + u.length := by simp only [cc] at *; omega
    set p := P - cc w f i
    have hy : (u.drop p).take L = (u.drop (p + L)).take L := by
      apply List.ext_getElem?
      intro l
      by_cases hl : l < L
      · rw [List.getElem?_take_of_lt hl, List.getElem?_take_of_lt hl, List.getElem?_drop,
          List.getElem?_drop, hval _ (by omega), hval _ (by omega),
          show cc w f i + (p + l) = P + l by omega, show cc w f i + (p + L + l) = P + L + l by omega]
        exact hh l hl
      · simp [List.getElem?_take, hl]
    have hdec : u = u.take p ++ (u.drop p).take L ++ (u.drop (p + L)).take L ++ u.drop (p + 2 * L) := by
      have e1 : u.drop p = (u.drop p).take L ++ u.drop (p + L) := by
        have t := (List.take_append_drop L (u.drop p)).symm
        rw [List.drop_drop] at t
        convert t using 2
      have e2 : u.drop (p + L) = (u.drop (p + L)).take L ++ u.drop (p + 2 * L) := by
        have t := (List.take_append_drop L (u.drop (p + L))).symm
        rw [List.drop_drop] at t
        rw [show p + 2 * L = p + L + L by omega]; exact t
      conv_lhs => rw [← List.take_append_drop p u, e1, e2]
      simp only [List.append_assoc]
    rw [← hy] at hdec
    have := hS _ _ _ hdec
    have hl := congrArg List.length this
    simp at hl; omega
  occ2 := by
    intro u v huv
    obtain ⟨x, hx⟩ : ∃ x, MustOcc S [u, v, x] = true := by
      clear mo hshort hsf hne; revert u v; revert S; decide
    obtain ⟨ι, hι⟩ := mo _ hx
    exact ⟨ι, by simpa using hι 0 (by simp), by simpa using hι 1 (by simp)⟩

theorem seg_val (hne : ∀ x, f x ≠ []) (i n r : ℕ) (hr : r < (F f (seg w i n)).length) :
    (F f (seg w i n))[r]? = gg w f (cc w f i + r) := by
  have hlen : (F f (seg w 0 (i+n))).length = cc w f i + (F f (seg w i n)).length := by
    rw [seg_image]; simp [cc]
  rw [gg_eq hne (n := i + n) (by simp only [cc] at *; omega), seg_image,
    List.getElem?_append_right (by simp [cc]), show cc w f i + r - (F f (seg w 0 i)).length = r by
      simp [cc]]

/-- **Main theorem (list form, class facts as hypothesis).** -/
theorem five_suffices_of_occ (S : Bool) (w : ℕ → Fin 3)
    (hsf : ∀ i p, 0 < p → ∃ l < p, w (i+l) ≠ w (i+p+l))
    (hav : ∀ l, Forb3 S (w l) (w (l+1)) (w (l+2)) = false)
    (mo : ∀ wd, MustOcc S wd = true → Occ w wd)
    (f : Fin 3 → List β) (hne : ∀ x, f x ≠ [])
    (hshort : ∀ i n, n ≤ 5 → SqFree (F f (seg w i n))) :
    ∀ i n, SqFree (F f (seg w i n)) := by
  intro i n x y z hxyz
  have hH := toH hne hsf S mo hshort
  by_contra hy
  have hL : 0 < y.length := List.length_pos_of_ne_nil hy
  obtain ⟨l, hl, hne'⟩ := hH.noSquare S mo hav (cc w f i + x.length) y.length hL
  apply hne'
  have hlen := congrArg List.length hxyz
  simp only [List.length_append] at hlen
  have v1 := seg_val hne i n (x.length + l) (by rw [hxyz]; simp; omega)
  have v2 := seg_val hne i n (x.length + y.length + l) (by rw [hxyz]; simp; omega)
  rw [show cc w f i + x.length + l = cc w f i + (x.length + l) by ring, ← v1,
    show cc w f i + x.length + y.length + l = cc w f i + (x.length + y.length + l) by ring, ← v2, hxyz]
  have e1 : (x ++ y ++ y ++ z)[x.length + l]? = y[l]? := by
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hl]
  have e2 : (x ++ y ++ y ++ z)[x.length + y.length + l]? = y[l]? := by
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
      show x.length + y.length + l - x.length = y.length + l by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hl]
  rw [e1, e2]

end
end CU
