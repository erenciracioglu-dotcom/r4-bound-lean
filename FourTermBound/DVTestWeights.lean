module

public import FourTermBound.DVTestNet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

def bump (G : Law d k) (R : ℝ) (z x : Point d k) :=
  max 0 (2*error R - rho G R x z)

def mass (G : Law d k) (R : ℝ) (x : Point d k) :=
  ∑ z ∈ centers d k R, bump G R z x

def basis (G : Law d k) (R : ℝ) (z x : Point d k) := bump G R z x / mass G R x

lemma bump_nn : 0 ≤ bump G R z x := le_max_left _ _

lemma bump_move (z : Point d k) :
    |bump G R z x - bump G R z y| ≤ rho G R x y := by
  have hh := abs_le.mp (compare (G:=G) (R:=R) (x:=x) (y:=y) z)
  have hp := rho_nn (G:=G) (R:=R) (x:=x) (y:=y)
  rw [bump,bump,max_def,max_def,abs_le]
  split_ifs <;> constructor <;> linarith

lemma mass_move :
    |mass G R x - mass G R y| ≤ (centers d k R).card * rho G R x y := by
  rw [mass,mass,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun z _ => bump_move z)).trans_eq (by rw [sum_const,nsmul_eq_mul])

lemma above (z : Point d k) (hz : z ∈ centers d k R) :
    bump G R z x ≤ mass G R x := by
  unfold mass
  exact single_le_sum (f := fun z => bump G R z x) (fun _ _ => bump_nn) hz

lemma lower_mass (hR : 100 ≤ R) : error R ≤ mass G R x := by
  obtain ⟨z,hz,he⟩ := cover hR G x
  apply le_trans _ (above z hz)
  exact le_max_of_le_right (by linarith only [he])

lemma mass_pos (hR : 100 ≤ R) : 0 < mass G R x :=
  (exp_pos _).trans_le (lower_mass hR)

lemma basis_range (hR : 100 ≤ R) (hz : z ∈ centers d k R) :
    0 ≤ basis G R z x ∧ basis G R z x ≤ 1 :=
  ⟨div_nonneg bump_nn (mass_pos hR).le,(div_le_one (mass_pos hR)).mpr (above z hz)⟩

lemma unit_sum (hR : 100 ≤ R) :
    (∑ z ∈ centers d k R, basis G R z x) = 1 := by
  simp only [basis,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (mass_pos hR).ne'

lemma same_weight (G : Law d k) (R : ℝ) (z x : Point d k) (u : Pt d) (v : Pt k) :
    basis G R z (G.prod x (asReal u,asReal v)) = basis G R z x := by
  simp only [basis,mass,bump,invariant]

lemma close_weight (h : basis G R z x ≠ 0) : rho G R x z ≤ 2*error R := by
  by_contra! ht
  apply h
  rw [basis,bump,max_eq_left (sub_nonpos.mpr ht.le),zero_div]

end DI.Cover
end FourTerm
