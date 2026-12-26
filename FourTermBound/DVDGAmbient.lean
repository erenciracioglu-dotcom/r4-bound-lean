module

public import FourTermBound.DVDGModel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {ξ ζ : Padded I}

variable {f : Pt I.n → ℂ} {P : DI.Sample.Path I.n J.n} {a : Pt J.n} {ε : ℝ}

open Pairing

def truncation (I : Box) (f : Pt I.n → ℂ) (ε : ℝ) : Series I.n where
  freq := ((pairing I).modes (extension I f) ε).image (frequency I)
  coef := (pairing I).coeff (extension I f) ∘ Function.invFun (frequency I)

lemma truncation_val (I : Box) (f : Pt I.n → ℂ) (ε : ℝ) (x : Pt I.n) :
    (truncation I f ε).approx x = (pairing I).partialSum (extension I f) ε (pad I x) := by
  rw [Series.approx,truncation]
  simp only
  rw [sum_image (freq_inj I).injOn]
  apply sum_congr rfl
  intro ζ _
  rw [Function.comp_apply,Function.leftInverse_invFun (freq_inj I) ζ,character_pad]

lemma truncation_cap (hf : BoundedInput I f) (hε : 0 < ε) (he : 2 ≤ exp R * ε^2) :
    (truncation I f ε).Small R := by
  let T := truncation I f ε
  have hh : ∑ ξ ∈ T.freq, ‖T.coef ξ‖ ≤ (T.freq.card:ℝ) := by
    apply (sum_le_sum (s:=T.freq) (g:=fun _ => (1:ℝ))
      (fun _ _ => (pairing I).coeff_cap (cap hf) _)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
  have ht : (T.freq.card:ℝ)*ε^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (sq_nonneg ε)).trans
      ((pairing I).count (power_cap hf) hε.le)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  apply le_trans _ he
  change ((T.freq.card:ℝ)+∑ ξ ∈ T.freq, ‖T.coef ξ‖)*ε^2 ≤ 2
  rw [add_mul]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg ε)]

def rest (I : Box) (f : Pt I.n → ℂ) (ε : ℝ) :=
  extension I f - (pairing I).partialSum (extension I f) ε

lemma rest_cap (hf : BoundedInput I f) (ε : ℝ) : power (rest I f ε) ≤ 1 :=
  ((pairing I).clipped_power _ _).trans (power_cap hf)

lemma rest_flat (I : Box) (f : Pt I.n → ℂ) (hε : 0 ≤ ε) :
    (pairing I).Flat (rest I f ε) ε := (pairing I).clipped_flat _ hε

lemma rest_site (hr : Ranges I J N U b) (hf : BoundedInput I f) (ε : ℝ)
    (hP : P ∈ (rule I J.n U).nodes) (ha : a ∈ J.sites) :
    (f - (truncation I f ε).approx) (site P a) = rest I f ε (pad I (site P a)) := by
  rw [rest,Pi.sub_apply,Pi.sub_apply,agrees hr hf hP ha,truncation_val]

end DG
end FourTerm
