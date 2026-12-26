module

public import FourTermBound.DVLinearPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

/-- Coordinatewise approximation in the ambient box, at a specified modulus. -/
def NearGrid (I : Box) (D : ℕ) (R : ℝ) (x : Vec I.n) : Prop :=
  ∀ i, ∃ z : ℤ, |x i-(z:ℝ)/D| *I.H i ≤ R

lemma NearGrid.zero (I : Box) (D : ℕ) : NearGrid I D 0 0 :=
  fun i => ⟨0,by simp⟩

lemma NearGrid.raise (h : NearGrid I D R x) (hr : R ≤ L) : NearGrid I D L x := by
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,hz.trans hr⟩

lemma NearGrid.later (h : NearGrid I D R x) (hd : D ∣ Q) (hq : 0 < Q) :
    NearGrid I Q R x := by
  obtain ⟨q,rfl⟩ := hd
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pos_of_mul_pos_left hq)
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨z*q,?_⟩
  push_cast
  rwa [mul_div_mul_right _ _ hq']

lemma NearGrid.plus (hx : NearGrid I D R x) (hy : NearGrid I D L y) :
    NearGrid I D (R+L) (x+y) := by
  intro i
  obtain ⟨s,hs⟩ := hx i
  obtain ⟨t,ht⟩ := hy i
  refine ⟨s+t,?_⟩
  rw [Int.cast_add,add_div,Pi.add_apply,add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add hs ht)

lemma NearGrid.minus (hx : NearGrid I D R x) (hy : NearGrid I D L y) :
    NearGrid I D (R+L) (x-y) := by
  intro i
  obtain ⟨s,hs⟩ := hx i
  obtain ⟨t,ht⟩ := hy i
  refine ⟨s-t,?_⟩
  rw [Int.cast_sub,sub_div,Pi.sub_apply,sub_sub_sub_comm]
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add hs ht)

lemma large_mean (hv : DI.Slice L I V)
    (hh : exp (-L) ≤ ‖cavg V.support (fun z => wave (form c x z))‖) :
    NearGrid I V.step (exp (2*L)) x :=
  fun i => ⟨_,Phase.precision hv hh i⟩

end DE
end FourTerm
