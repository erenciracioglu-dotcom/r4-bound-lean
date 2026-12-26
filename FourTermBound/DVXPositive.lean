module

public import FourTermBound.DVXCell
public import FourTermBound.DVXNine
public import FourTermBound.DVProgGood

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b r : ℝ} {d : ℕ}

/-- The coordinates of a box with a positive side. -/
abbrev Pos (m : Fin d → ℕ) := {i : Fin d // 0 < m i}

/-- The number of positive sides. -/
def posCard (m : Fin d → ℕ) : ℕ := Fintype.card (Pos m)

def posEquiv (m : Fin d → ℕ) : Fin (posCard m) ≃ Pos m := (Fintype.equivFin (Pos m)).symm

/-- The positive sides, listed. -/
def thinSide (m : Fin d → ℕ) : Fin (posCard m) → ℕ := fun a => m (posEquiv m a).1

lemma thinSide_pos (m : Fin d → ℕ) (a : Fin (posCard m)) : 0 < thinSide m a :=
  (posEquiv m a).2

/-- The rows of a progression that belong to the positive sides. -/
def thinRows (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ) :
    Matrix (Fin (posCard m)) (Fin J.n) ℤ := fun a => V (posEquiv m a).1

/-- A point of the thin box as a point of the full box: zero on the sides
of length zero. -/
def spread (m : Fin d → ℕ) (w : Pt (posCard m)) : Pt d :=
  fun i => if h : 0 < m i then w ((posEquiv m).symm ⟨i,h⟩) else 0

def squeeze (m : Fin d → ℕ) (v : Pt d) : Pt (posCard m) := fun a => v (posEquiv m a).1

lemma spread_pos (m : Fin d → ℕ) (w : Pt (posCard m)) (a : Fin (posCard m)) :
    spread m w (posEquiv m a).1 = w a := by
  unfold spread
  rw [dite_eq_left (posEquiv m a).2]
  congr 1
  exact (posEquiv m).symm_apply_apply a

lemma spread_zero (m : Fin d → ℕ) (w : Pt (posCard m)) {i : Fin d} (h : ¬ 0 < m i) :
    spread m w i = 0 := by
  unfold spread
  rw [dite_eq_right h]

lemma spread_at (m : Fin d → ℕ) (w : Pt (posCard m)) {i : Fin d} (h : 0 < m i) :
    spread m w i = w ((posEquiv m).symm ⟨i,h⟩) := by
  unfold spread
  rw [dite_eq_left h]

lemma spread_inj (m : Fin d → ℕ) {w w' : Pt (posCard m)} (h : spread m w = spread m w') :
    w = w' := by
  funext a
  have h1 := congrFun h (posEquiv m a).1
  rwa [spread_pos,spread_pos] at h1

/-- A sum over all coordinates of a function that vanishes on the sides of
length zero is the sum over the positive sides. -/
lemma sum_pos {R : Type} [AddCommMonoid R] (m : Fin d → ℕ) (F : Fin d → R)
    (hF : ∀ i, ¬ 0 < m i → F i = 0) : ∑ i, F i = ∑ a, F (posEquiv m a).1 :=
  calc ∑ i, F i = ∑ i ∈ univ.filter (fun i => 0 < m i), F i :=
        (sum_filter_of_ne fun i _ hne => by_contra fun h => hne (hF i h)).symm
    _ = ∑ i : Pos m, F i.1 := Finset.sum_subtype _ (by simp) F
    _ = ∑ a, F (posEquiv m a).1 := ((posEquiv m).sum_comp (fun i : Pos m => F i.1)).symm

lemma prod_pos {R : Type} [CommMonoid R] (m : Fin d → ℕ) (F : Fin d → R)
    (hF : ∀ i, ¬ 0 < m i → F i = 1) : ∏ i, F i = ∏ a, F (posEquiv m a).1 :=
  calc ∏ i, F i = ∏ i ∈ univ.filter (fun i => 0 < m i), F i :=
        (prod_filter_of_ne fun i _ hne => by_contra fun h => hne (hF i h)).symm
    _ = ∏ i : Pos m, F i.1 := Finset.prod_subtype _ (by simp) F
    _ = ∏ a, F (posEquiv m a).1 := ((posEquiv m).prod_comp (fun i : Pos m => F i.1)).symm

lemma spread_vecMul (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ) (w : Pt (posCard m)) :
    vecMul (spread m w) V = vecMul w (thinRows V m) := by
  funext j
  show ∑ i, spread m w i * V i j = ∑ a, w a * V (posEquiv m a).1 j
  rw [sum_pos m (fun i => spread m w i * V i j)
    (fun i h => by rw [spread_zero m w h,zero_mul])]
  exact sum_congr rfl fun a _ => by rw [spread_pos]

lemma spread_mem (m : Fin d → ℕ) (hr : 0 ≤ r) (w : Pt (posCard m)) :
    spread m w ∈ Progression.box m r ↔ w ∈ Progression.box (thinSide m) r := by
  rw [Progression.mem,Progression.mem]
  constructor
  · intro h a
    have h1 := h (posEquiv m a).1
    rw [spread_pos] at h1
    exact h1
  · intro h i
    by_cases hi : 0 < m i
    · have h1 := h ((posEquiv m).symm ⟨i,hi⟩)
      have e : (posEquiv m ((posEquiv m).symm ⟨i,hi⟩)).1 = i := by
        rw [Equiv.apply_symm_apply]
      unfold thinSide at h1
      rw [e] at h1
      rw [spread_at m w hi]
      exact h1
    · rw [spread_zero m w hi,Int.cast_zero,abs_zero]
      exact mul_nonneg hr (Nat.cast_nonneg _)

lemma spread_squeeze (m : Fin d → ℕ) {v : Pt d} (hv : v ∈ Progression.box m r) :
    spread m (squeeze m v) = v := by
  funext i
  by_cases hi : 0 < m i
  · rw [spread_at m _ hi]
    unfold squeeze
    rw [Equiv.apply_symm_apply]
  · rw [spread_zero m _ hi]
    have h := Progression.mem.mp hv i
    have hm : m i = 0 := Nat.eq_zero_of_not_pos hi
    rw [hm,Nat.cast_zero,mul_zero] at h
    have h0 : (v i:ℝ) = 0 := abs_nonpos_iff.mp h
    exact_mod_cast h0.symm

lemma squeeze_mem (m : Fin d → ℕ) (hr : 0 ≤ r) {v : Pt d} (hv : v ∈ Progression.box m r) :
    squeeze m v ∈ Progression.box (thinSide m) r :=
  (spread_mem m hr _).mp (by rw [spread_squeeze m hv]; exact hv)

/-- The quadratic polynomial on the positive sides. -/
def thinQuad (Q : _root_.FourTerm.Quad d) (m : Fin d → ℕ) :
    _root_.FourTerm.Quad (posCard m) :=
  ⟨Q.c,fun a => Q.l (posEquiv m a).1,fun a a' => Q.q (posEquiv m a).1 (posEquiv m a').1⟩

lemma thinQuad_eval (Q : _root_.FourTerm.Quad d) (m : Fin d → ℕ) (w : Pt (posCard m)) :
    (thinQuad Q m).eval w = Q.eval (spread m w) := by
  have h1 : ∑ i, Q.l i * (spread m w i:ℝ) = ∑ a, Q.l (posEquiv m a).1 * (w a:ℝ) := by
    rw [sum_pos m (fun i => Q.l i * (spread m w i:ℝ))
      (fun i h => by rw [spread_zero m w h,Int.cast_zero,mul_zero])]
    exact sum_congr rfl fun a _ => by rw [spread_pos]
  have h2 : ∑ i, ∑ j, Q.q i j * (spread m w i:ℝ) * (spread m w j:ℝ) =
      ∑ a, ∑ a', Q.q (posEquiv m a).1 (posEquiv m a').1 * (w a:ℝ) * (w a':ℝ) := by
    rw [sum_pos m (fun i => ∑ j, Q.q i j * (spread m w i:ℝ) * (spread m w j:ℝ))
      (fun i h => by
        rw [spread_zero m w h]
        simp)]
    apply sum_congr rfl
    intro a _
    rw [sum_pos m (fun j => Q.q (posEquiv m a).1 j * (spread m w (posEquiv m a).1:ℝ) *
        (spread m w j:ℝ))
      (fun j h => by rw [spread_zero m w h,Int.cast_zero,mul_zero])]
    exact sum_congr rfl fun a' _ => by rw [spread_pos,spread_pos]
  unfold _root_.FourTerm.Quad.eval thinQuad
  rw [h1,h2]

lemma sharpRank_pow (hD : (10:ℝ)^600 ≤ b) : DG.Model.sharpRank b ≤ b^125 := by
  have hb1 : 1 ≤ b := DA.Price.one hD
  have h10 : (10:ℝ)^544 ≤ b := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hD
  have h5 : b ≤ b^5 := le_self_pow₀ hb1 (by norm_num)
  calc DG.Model.sharpRank b ≤ 10^544 * b^120 := sharpRank_le hD
    _ ≤ b^5 * b^120 := mul_le_mul_of_nonneg_right (h10.trans h5)
        (pow_nonneg (zero_le_one.trans hb1) _)
    _ = b^125 := (pow_add b 5 120).symm

lemma cellGap_le (hD : (10:ℝ)^600 ≤ b) : cellGap b ≤ b^170 := by
  have hb1 : 1 ≤ b := DA.Price.one hD
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have h567 : (10:ℝ)^567 ≤ b := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hD
  have h4 : (4:ℝ) ≤ 10^56 :=
    (by norm_num : (4:ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))
  have h545 : 4*(10:ℝ)^544 ≤ b :=
    calc 4*(10:ℝ)^544 ≤ 10^56*10^544 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 10^600 := (pow_add (10:ℝ) 56 544).symm
      _ ≤ b := hD
  have hlog : log b ≤ b := Real.log_le_self hb0
  have hlog0 : 0 ≤ log b := Real.log_nonneg hb1
  have hG : sharpGap b ≤ b^162 :=
    calc sharpGap b ≤ 10^567*(b^160*log b) := sharpGap_le hD
      _ ≤ b*(b^160*b) := mul_le_mul h567
          (mul_le_mul_of_nonneg_left hlog (pow_nonneg hb0 _))
          (mul_nonneg (pow_nonneg hb0 _) hlog0) hb0
      _ = b^162 := by ring
  have hR : 4*DG.Model.sharpRank b ≤ b^121 :=
    calc 4*DG.Model.sharpRank b ≤ 4*(10^544*b^120) := by linarith only [sharpRank_le hD]
      _ = (4*10^544)*b^120 := by ring
      _ ≤ b*b^120 := mul_le_mul_of_nonneg_right h545 (pow_nonneg hb0 _)
      _ = b^121 := by ring
  have h162 : b^162 ≤ b^169 := pow_le_pow_right₀ hb1 (by norm_num)
  have h121 : b^121 ≤ b^169 := pow_le_pow_right₀ hb1 (by norm_num)
  have h2 : (2:ℝ) ≤ b :=
    (by norm_num : (2:ℝ) ≤ 10).trans
      ((le_self_pow₀ (by norm_num : (1:ℝ) ≤ 10) (by norm_num : 567 ≠ 0)).trans h567)
  have hfin : 2*b^169 ≤ b^170 :=
    calc 2*b^169 ≤ b*b^169 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hb0 _)
      _ = b^170 := by ring
  unfold cellGap
  linarith only [hG,hR,h162,h121,hfin]

lemma posCard_le (m : Fin d → ℕ) : posCard m ≤ d := by
  unfold posCard
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

lemma thin_card (m : Fin d → ℕ) :
    (Progression.box (thinSide m) 1).card = (Progression.box m 1).card := by
  rw [box_card_one,box_card_one,prod_pos m (fun i => 2*m i+1)
    (fun i h => by rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero,Nat.zero_add])]
  rfl

/-- The positive sides of a cell are a good progression of the padded
group, in the sense of the test construction. -/
theorem Cell.good (A : Cell J b) (hD : (10:ℝ)^600 ≤ b) (hn : (J.n:ℝ) ≤ b) :
    Progression.Good J (thinRows A.V A.m) (thinSide A.m) b where
  large := le_trans (by norm_num) hD
  dims := hn
  rank := (Nat.cast_le.mpr (posCard_le A.m)).trans (A.small.trans (sharpRank_pow hD))
  pos := thinSide_pos A.m
  proper := by
    intro w hw w' hw' he
    have e1 : Progression.linear J A.V (spread A.m w) =
        Progression.linear J A.V (spread A.m w') := by
      rw [Progression.linear,Progression.linear,spread_vecMul,spread_vecMul]
      exact he
    exact spread_inj A.m (A.proper ((spread_mem A.m (by norm_num) w).mpr hw)
      ((spread_mem A.m (by norm_num) w').mpr hw') e1)
  dense := by
    rw [thin_card]
    refine le_trans (mul_le_mul_of_nonneg_right (exp_monotone ?_) (Nat.cast_nonneg _)) A.dense
    linarith only [cellGap_le hD]

end DX
end FourTerm
