module

public import FourTermBound.DVDFProductMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {v : κ → β} {H : (κ → β) → Prop}

def feature (μ : β → Measure α) (v : κ → β) (z : β → α) (w : κ → α) :=
  ∏ j, kernel (μ (v j)) (z (v j)) (w j)

def coeff (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (v : κ → β) (w : κ → α) :=
  mass ν fun x => a x * feature μ v (X x) w

def array (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (H : (κ → β) → Prop) (w : κ → β × α) :=
  if H (Prod.fst ∘ w) then coeff μ ν X a (Prod.fst ∘ w) (Prod.snd ∘ w) else 0

omit [DecidableEq κ] in
lemma array_read (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (H : (κ → β) → Prop) (v : κ → β) (w : κ → α) :
    array μ ν X a H (join v w) = if H v then coeff μ ν X a v w else 0 := by
  unfold array
  simp only [show Prod.fst ∘ join v w = v from rfl,show Prod.snd ∘ join v w = w from rfl]

lemma reproduce (h : ∀ i, Full (μ i)) (v : κ → β) (x y : β → α) (z : κ → α) :
    total (μ ∘ v) univ (fun w => feature μ v x w * feature μ v y w) z =
      feature μ v x (y ∘ v) := by
  unfold feature
  simp only [← prod_mul_distrib]
  rw [factor_sum (μ ∘ v) univ (fun i b =>
    kernel (μ (v i)) (x (v i)) b * kernel (μ (v i)) (y (v i)) b)]
  exact prod_congr rfl fun i _ => (h (v i)).reproduce _ _

lemma test_coeff (h : ∀ i, Full (μ i)) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (v : κ → β) (y : β → α) (z : κ → α) :
    total (μ ∘ v) univ (fun w => coeff μ ν X a v w * feature μ v y w) z =
      coeff μ ν X a v (y ∘ v) := by
  have he w : coeff μ ν X a v w * feature μ v y w =
      mass ν (fun x => a x*(feature μ v (X x) w * feature μ v y w)) := by
    simp only [coeff,mass,sum_mul,mul_assoc]
  simp_rw [he]
  rw [total_mass (μ ∘ v) univ ν (fun x w => a x*(feature μ v (X x) w * feature μ v y w))]
  simp only [scale,reproduce h,coeff]

lemma square_coeff (h : ∀ i, Full (μ i)) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (v : κ → β) (z : κ → α) :
    total (μ ∘ v) univ (fun w => coeff μ ν X a v w ^ 2) z =
      mass ν (fun x => a x * coeff μ ν X a v (X x ∘ v)) := by
  have he w : coeff μ ν X a v w ^ 2 =
      mass ν (fun x => a x*(coeff μ ν X a v w * feature μ v (X x) w)) := by
    rw [sq]
    conv_lhs => rhs; rw [coeff,mass]
    rw [mass,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [he]
  rw [total_mass (μ ∘ v) univ ν (fun x w => a x*(coeff μ ν X a v w * feature μ v (X x) w))]
  simp only [scale,test_coeff h]

end DF.Tensor
end FourTerm
