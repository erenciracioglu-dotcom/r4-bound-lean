module

public import FourTermBound.DVDFRepresent
public import FourTermBound.DVDFPartMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel
variable {α Ω : Type} {S : Finset Ω} {μ : β → Measure α} {X : Ω → β → α}

def uniform (S : Finset Ω) : Measure Ω where
  atoms := S
  mass _ := (S.card:ℝ)⁻¹
  pos _ _ := by positivity

lemma unif (S : Finset Ω) (f : Ω → ℝ) : mass (uniform S) f = avg S f := by
  rw [Tensor.mass,avg,div_eq_inv_mul,mul_sum]
  rfl

lemma full (hs : S.Nonempty) : Full (uniform S) := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  exact ⟨by simp only [uniform,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'],fun _ _ =>
    inv_pos.mpr hp⟩

omit [DecidableEq β] in
lemma part_mean {w : β → α} (S : Finset Ω) (X : Ω → β → α) (t : Finset β)
    (a : Ω → ℝ) :
    mass (uniform S) (part X a t w) =
      avg (S.filter (agrees X t w)) a * mass (uniform S) (part X (fun _ => 1) t w) := by
  rw [unif,unif,avg,avg,avg]
  simp only [part,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases he : (S.filter (agrees X t w)).Nonempty
  · have hp : ((S.filter (agrees X t w)).card:ℝ) ≠ 0 :=
      by exact_mod_cast (card_pos.mpr he).ne'
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp]
  rw [not_nonempty_iff_eq_empty.mp he]
  simp

variable [DecidableEq α]

omit [DecidableEq β] in
lemma amount_mean (h : ∀ i, Full (μ i)) {w : β → α} (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (S : Finset Ω) (X : Ω → β → α) (a : Ω → ℝ) :
    amount μ (uniform S) X a t w =
      avg (S.filter (agrees X t w)) a * amount μ (uniform S) X (fun _ => 1) t w := by
  apply mul_left_cancel₀ (prob_pos h hw).ne'
  rw [← mass_part h hw,mul_left_comm (prob _ _ _),← mass_part h hw,part_mean]

omit [DecidableEq β] in
lemma positive (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (t : Finset β) (w : β → α) :
    0 ≤ amount μ ν X (fun _ => 1) t w := by
  rw [amount,Tensor.mass]
  exact sum_nonneg fun x hx => mul_nonneg ((restricted ν μ X t w).pos x hx) zero_le_one


end DF.Residues
end FourTerm
