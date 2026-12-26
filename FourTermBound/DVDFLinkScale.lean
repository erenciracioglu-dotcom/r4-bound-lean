module

public import FourTermBound.DVDFLink

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq β] [Fintype β] [DecidableEq κ] in
lemma coeff_scale (μ : β → Measure α) (m : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (v : κ → β) (w : κ → α) (C : ℝ) :
    coeff μ m X (fun x => C*a x) v w = C*coeff μ m X a v w := by
  simp only [coeff,mul_assoc,weight_move]

omit [DecidableEq β] [Fintype β] in
lemma term_scale (μ : β → Measure α) (ν : β → Measure δ) (K : β → δ → Measure α)
    (m : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (n : Measure Ξ) (Y : Ξ → β → δ) (b : Ξ → ℝ)
    (z : β → α) (y : β → δ) (v : κ → β) (C D : ℝ) :
    term μ ν K m X (fun x => C*a x) n Y (fun y => D*b y) z y v =
      (C*D)*term μ ν K m X a n Y b z y v := by
  have hh : coeff μ m X (fun x => C*a x) v = fun u => C*coeff μ m X a v u :=
    funext fun _ => coeff_scale _ _ _ _ _ _ _
  simp only [term,mix,hh,coeff_scale,scale]
  rw [← scale]
  congr 2
  ext u
  ring

namespace Link
variable {P : Link Ω Ξ β α δ}
omit [DecidableEq β] in
lemma rest_scale (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) (C D : ℝ) :
    P.rest (fun x => C*a x) (fun y => D*b y) = (C*D)*P.rest a b := by
  simp only [rest,contribution,term_scale,mul_sum,mul_ite,mul_zero]

omit [DecidableEq β] in
lemma pairing_scale (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) (C D : ℝ) :
    P.pairing (fun x => C*a x) (fun y => D*b y) = (C*D)*P.pairing a b := by
  rw [pairing,pairing,weight_move,weight_move,rest_scale]
  ring

omit [DecidableEq β] in
lemma divide_rest (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) {C D : ℝ}
    :
    P.rest (fun x => a x/C) (fun y => b y/D) = P.rest a b/(C*D) := by
  simp_rw [div_eq_inv_mul]
  rw [rest_scale,mul_inv]

end Link
end DF.Tensor
end FourTerm
