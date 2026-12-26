module

public import FourTermBound.DVMesh
public import FourTermBound.DVAligned

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {u : Pt k} {T : Vec d → ℂ} {q : ℕ} {A : Fin k → Vec a} {v : Pt a}

def changeCost (b : ℝ) (a : ℕ) :=
  exp (b^12/2) * (8*(a*(exp (-(b^151))*exp (b^149)))) + 2*exp (-(b^12/3))

lemma mode_shift (hb : 100 ≤ b) (hN : ∀ i, 0 < N i)
    (ht : Mode F b u T) (hq : 0 < q)
    (hf : Few (mesh M) (coeff R U g M u T) (b^10))
    (ha : ∀ m ∈ above (mesh M) (coeff R U g M u T) (b^12), Aligned N b q A u (freq M m))
    (hv : v ∈ boxShifts (squares N) (exp (-(b^151))) q) (z : Pt a) (Z : Vec k) :
    ‖(∑ m ∈ mesh M, term R U g M u T (z+v) (Z+action A v) m) -
      ∑ m ∈ mesh M, term R U g M u T z Z m‖ ≤ changeCost b a := by
  let c := coeff R U g M u T
  let Δ := fun m => term R U g M u T (z+v) (Z+action A v) m - term R U g M u T z Z m
  have hu : 1 ≤ b := by linarith only [hb]
  have h₁ := pow_le_pow_right₀ hu (by decide : 10 ≤ 12)
  have h₂ := hb.trans (le_self_pow₀ hu (by decide : (12:ℕ) ≠ 0))
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ Δ).trans
  have hs : (∑ m ∈ mesh M, ‖Δ m‖) = (∑ m ∈ above (mesh M) c (b^12), ‖Δ m‖) +
      ∑ m ∈ below (mesh M) c (b^12), ‖Δ m‖ := by
    simpa only [not_le,above,below] using
      (sum_filter_add_sum_filter_not (mesh M) (fun m => exp (-(b^12)) ≤ ‖c m‖)
        (fun m => ‖Δ m‖)).symm
  rw [hs,changeCost]
  apply add_le_add
  · apply le_trans (sum_le_sum fun m hm => (ha m hm).change (R:=R) (U:=U) (g:=g) ht hq hN hv z Z)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hf _ h₁) (by positivity)
  · have he (m : Pt a) : ‖Δ m‖ ≤ 2*‖c m‖ := by
      apply (norm_sub_le _ _).trans
      simp only [c,term,norm_mul,wave.norm,mul_one,two_mul]
      exact le_rfl
    apply le_trans (sum_le_sum fun m _ => he m)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.tail h₁ h₂) (by norm_num)

theorem full_shift (hb : 100 ≤ b) (hN : ∀ i, 0 < N i) (E : Expansion F b) (hq : 0 < q)
    (hf : ∀ u ∈ E.rows, Few (mesh M) (coeff R U g M u (E.T u)) (b^10))
    (ha : ∀ u ∈ E.rows, ∀ m ∈ above (mesh M) (coeff R U g M u (E.T u)) (b^12),
      Aligned N b q A u (freq M m))
    (hv : v ∈ boxShifts (squares N) (exp (-(b^151))) q) (z : Pt a) (Z : Vec k) :
    ‖full R U g M E (z+v) (Z+action A v) - full R U g M E z Z‖ ≤
      exp (b^6) * changeCost b a := by
  rw [full,full,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum fun u hu =>
    mode_shift hb hN (E.modes u hu) hq (hf u hu) (ha u hu) hv z Z)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right E.count (by unfold changeCost; positivity)

end DJ
end FourTerm
