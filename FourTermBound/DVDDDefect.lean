module

public import FourTermBound.DVDDTube
public import FourTermBound.DVDDPolar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

/-- A common-denominator approximation to the polar form on the first span. -/
structure Approximation (J : Box) (X : Line J.n d) (U : Submodule ℝ (Twin J.n d))
    (P F : Bi (Twin J.n d)) (q : ℕ) (L : ℝ) : Prop where
  symm : Symmetric F
  pos : 0 < q
  cost : (q:ℝ) ≤ exp L
  integer : Integral q F
  bound : ∀ z ∈ U, ∀ w ∈ U, ∀ s t, 0 ≤ s → 0 ≤ t → Tube J X z s → Tube J X w t →
    |P z w-F z w| ≤ exp L*s*t

lemma Integral.defect_int (G : Law d 1) (h : Integral q F) (p : Pt d)
    (x : Pt J.n) (r : Pt d) :
    ∃ k : ℤ, (q:ℝ)*defect G F (asReal p) (lattice x r) = k := by
  obtain ⟨a,ha⟩ := h 0 x p r
  obtain ⟨c,hc⟩ := skew_int G p r
  have hv : lattice (0:Pt J.n) p = vertical J.n (asReal p) := by
    simp [lattice,vertical,asReal_zero]
  rw [hv] at ha
  refine ⟨a-(q:ℤ)*c,?_⟩
  change (q:ℝ) * (F (vertical J.n (asReal p)) (lattice x r) - skew G (asReal p) (asReal r)) = _
  rw [mul_sub,ha,hc]
  push_cast
  rfl

lemma close_integer {z : ℝ} (hq : 0 < q) (hc : (q:ℝ) ≤ exp L)
    (hz : |z| < exp (-L)) (h : ∃ k : ℤ, (q:ℝ)*z = k) : z = 0 := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs : |(k:ℝ)| < 1 := by
    rw [← hk,abs_mul,abs_of_pos hp]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hz hp)
    exact (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
      (by rw [← exp_add,add_neg_cancel,exp_zero])
  have he : k = 0 := by
    by_contra h
    exact (not_le_of_gt hs) (by exact_mod_cast Int.one_le_abs h)
  rw [he,Int.cast_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_left hp.ne'

lemma Approximation.estimate (h : Approximation J X U P F q L)
    (hp : Polar G X Z P) (hg : LowLaw G L) {x : Pt J.n} {p : Pt d} {y : Vec d}
    (hy : vertical J.n y ∈ U) (hb : Bounded y (exp L)) (hw : lattice x p ∈ U)
    (ht : Tube J X (lattice x p) (exp (-B))) :
    |defect G F y (lattice x p)| ≤ exp L * exp L * exp (-B) + exp L * exp L * exp (-B) := by
  have h₁ := h.bound _ hy _ hw _ _ (exp_pos _).le (exp_pos _).le
    (Tube.vertical (exp_pos _).le hb) ht
  have h₂ := hg y (X x-asReal p) _ _ (exp_pos _).le (exp_pos _).le hb
    (Tube.lattice.mp ht).2 0
  rw [cross_diff',Pi.sub_apply] at h₂
  have he : P (vertical J.n y) (lattice x p) = G.cross y (X x) 0 := hp.vert _ _ _
  rw [he,abs_sub_comm] at h₁
  rw [defect_at]
  exact (abs_sub_le _ (G.cross y (X x) 0) _).trans (add_le_add h₁ h₂)

end DD
end FourTerm
