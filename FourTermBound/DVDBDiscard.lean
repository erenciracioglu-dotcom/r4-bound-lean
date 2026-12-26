module

public import FourTermBound.DVDBModes
public import FourTermBound.DVDBFirst

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

lemma discard (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hu : U.Nonempty)
    (hd : ∀ x, |d x| ≤ exp (2*p)) (ht : First a p d Z T)
    (hc : ∀ χ ∈ retainSet a p d Z, ‖spec U χ-1‖ ≤ exp (-300*a*p)) :
    let V := repeatAvg Z T (DB.passes a p)
    |av (fun x => d x * blend U V x) - av (fun x => d x * V x)| ≤ exp (-100*a*p) := by
  intro V
  rw [← av_sub,← Real.norm_eq_abs,← Complex.norm_real]
  simp_rw [← mul_sub]
  rw [← duality]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun χ _ => per_mode ha hp ht.live hu hd ht.cap hc χ)).trans
  rw [← mul_sum]
  have hz := (div_le_iff₀ (size_pos.mpr ht.live)).mpr ht.cost
  apply le_trans (mul_le_mul_of_nonneg_left ((spec_sq ht.live).trans hz) (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only)

lemma recover_gain (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hu : U.Nonempty)
    (hd : ∀ x, |d x| ≤ exp (2*p)) (ht : First a p d Z T)
    (hc : ∀ χ ∈ retainSet a p d Z, ‖spec U χ-1‖ ≤ exp (-300*a*p)) :
    exp (-5*p) ≤ av (fun x => d x * blend U (repeatAvg Z T (DB.passes a p)) x) := by
  have ha' := mul_le_mul_of_nonneg_right ha (show 0 ≤ p by linarith only [hp])
  have he := exp_monotone (show -100*a*p ≤ -5*p by linarith only [ha',hp])
  have hb : 2*exp (-5*p) ≤ exp (-2*p) := by
    apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp (3*p) by
      linarith only [hp,add_one_le_exp (3*p)]) (exp_pos _).le)
    rw [← exp_add]; exact exp_monotone (by linarith only)
  linarith only [hb,he,ht.gain,(abs_le.mp (discard ha hp hu hd ht hc)).1]
end DB
end FourTerm
