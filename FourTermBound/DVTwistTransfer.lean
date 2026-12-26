module

public import FourTermBound.DVTwistPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

namespace ScalarWeight
variable {K K₀ K₁ K₂ : Pt I.n → ℂ} {ε : ℝ}

variable {V : Progressions A.total} {Q : Drawn A}

def sampleMean (Q : Drawn A) (V : Progressions A.total) (g : Pt I.n → ℂ) :=
  cavg V.support (fun z => g (Q.R.site z))

def siteMean (I : Box) (K g : Pt I.n → ℂ) :=
  cavg I.sites (fun x => K x*g x)

def Direct (Q : Drawn A) (V : Progressions A.total) (b : ℝ) (K : Pt I.n → ℂ) : Prop :=
  ∀ τ, Twist A (b^20000) τ →
    ‖sampleMean Q V τ - siteMean I K τ‖ ≤ exp (-(b^40000))

lemma sampled_sum {m : ℕ} (c : Fin m → ℂ) (u : Fin m → Pt I.n → ℂ) :
    sampleMean Q V (fun x => ∑ i, c i * u i x) =
      ∑ i, c i * sampleMean Q V (u i) := by
  simp only [sampleMean,cavg,← mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]

lemma site_sum {m : ℕ} (c : Fin m → ℂ) (u : Fin m → Pt I.n → ℂ) :
    siteMean I K (fun x => ∑ i, c i * u i x) =
      ∑ i, c i * siteMean I K (u i) := by
  simp only [siteMean,cavg,← mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by rw [mul_left_comm]

theorem Direct.transfer (hd : Direct Q V b K) (hb : 100 ≤ b)
    (hg : Mixture A ((b^2)^10000) (exp ((b^2)^10000)) g) :
    ‖sampleMean Q V g - siteMean I K g‖ ≤ exp (-(b^8)) := by
  rw [← pow_mul,show (2:ℕ)*10000 = 20000 by decide] at hg
  obtain ⟨m,c,u,hc,hu,he⟩ := hg
  rw [show g = _ from funext he,sampled_sum,site_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hm : ∑ i, ‖c i‖ ≤ exp (b^20000) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hc
  apply le_trans _ ((mul_le_mul_of_nonneg_right hm (exp_pos (-(b^40000))).le).trans
    (pay hb (by decide) (by decide)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (hd _ (hu i)) (norm_nonneg _)

end ScalarWeight
end LiftLaw
end DN
end FourTerm
