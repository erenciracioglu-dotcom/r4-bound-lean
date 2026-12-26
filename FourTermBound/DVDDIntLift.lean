module

public import FourTermBound.DVDDVectors
public import FourTermBound.DVDDParity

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

namespace Binary
variable {s : ℝ} {t : Pt m} {p : Pt d}

def lift (m d : ℕ) (a : Pt (m+d)) : Twin m d :=
  lattice (fun i => a (Fin.castAdd d i)) (fun i => a (Fin.natAdd m i))

lemma lift_append (x : Pt m) (p : Pt d) :
    lift m d (Fin.append x p) = lattice x p := by
  simp [lift]

lemma lift_add (x y : Pt (m+d)) :
    lift m d (x+y) = lift m d x + lift m d y := by
  unfold lift
  rw [← lattice_add]
  rfl

lemma lift_sub (x y : Pt (m+d)) :
    lift m d (x-y) = lift m d x - lift m d y := by
  rw [eq_sub_iff_add_eq,← lift_add,sub_add_cancel]

def fits (J : Box) (X : Line J.n d) (a : Pt (J.n+d)) (s : ℝ) :=
  Tube J X (lift J.n d a) s

lemma fits_append {x : Pt J.n} :
    fits J X (Fin.append x p) s ↔
      (∀ i, |(x i:ℝ)| ≤ s*J.H i) ∧ Bounded (X x-asReal p) s := by
  rw [fits,lift_append,Tube.lattice]

lemma shrink (J : Box) (X : Line J.n d) : Halves (fits J X) := by
  intro x s hs
  unfold fits at *
  rw [lift_add,← two_smul ℝ] at hs
  have hh := hs.smul (1/2)
  rw [smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_smul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),← div_eq_inv_mul] at hh
  exact hh

lemma zero_of_small {x : ℤ} (h : |(x:ℝ)| < 1) : x = 0 := by
  have hh : |x| < 1 := by exact_mod_cast h
  rw [abs_lt] at hh
  omega

lemma tiny {x : Pt J.n} (h : fits J X (Fin.append x p) s)
    (hs : s < 1) (ht : ∀ i, s*J.H i < 1) : x = 0 ∧ p = 0 := by
  obtain ⟨hx,hp⟩ := fits_append.mp h
  have he : x = 0 := funext fun i => zero_of_small ((hx i).trans_lt (ht i))
  refine ⟨he,funext fun j => zero_of_small (?_ : |(p j:ℝ)| < 1)⟩
  have hv := (hp j).trans_lt hs
  simpa only [he,map_zero,zero_sub,Pi.neg_apply,abs_neg,asReal] using hv

end Binary

end DD
end FourTerm
