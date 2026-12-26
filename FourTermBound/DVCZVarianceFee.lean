module

public import FourTermBound.DVCZOptions

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

namespace Span
variable (hS : Span a L H ρ m)
include hS

lemma shrink_fee : 4/H ≤ ρ := by
  rw [hS.save,div_le_div_iff₀ hS.hp (by have := hS.mp; positivity),hS.high]
  linarith only [hS.order_bound 1 20 (by decide),hS.size_m,hS.ap]

lemma exp_fee : exp (2/H) ≤ 1+ρ := by
  have hg : 2*(2/H) ≤ ρ := by rw [← mul_div_assoc,show (2:ℝ)*2=4 by norm_num]; exact hS.shrink_fee
  exact (exp_slight (div_nonneg (by norm_num) hS.hp.le)
    (by linarith only [hg,hS.tiny])).trans (by linarith only [hg])

lemma small_fee : ρ ≤ 1/(800*m) := by
  rw [hS.save]
  have := hS.mp
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [this])

lemma copies_fee : 100*ρ ≤ 1/(10^18:ℝ)*(1/(400*m))/4 := by
  rw [hS.save]
  have := hS.mp
  field_simp
  norm_num

lemma guard : (1+1/(400*m))*(1+ρ) ≤ 1+1/(200*m) := by
  have hh := hS.mp
  have hl : 1/(400*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr
    (by linarith only [hS.mo])
  have he : 1/(200*(m:ℝ)) = 2*(1/(400*m)) := by ring
  have hf : 1/(400*(m:ℝ)) = 2*(1/(800*m)) := by ring
  linarith only [mul_le_mul_of_nonneg_right hl hS.pos.le,he,hf,hS.small_fee]

lemma variance_pad (hr : Fine Γ r H ρ) :
    (1+1/(400*m))*size (padded Γ r H) ≤ (1+1/(200*m))*size (ball Γ r) := by
  have hg := (div_le_iff₀ hr.live).mp (hr.ratio hS.hp hS.pos.le)
  apply le_trans (mul_le_mul_of_nonneg_left hg (by have := hS.mp; positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hS.guard hr.live.le

lemma threshold : (m:ℝ)*ρ ≤ 1/2 := by
  rw [hS.save]
  have := hS.mp
  field_simp
  norm_num
end Span

end CZ
end FourTerm
