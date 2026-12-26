module

public import FourTermBound.DVCZInnerReg
public import FourTermBound.DVCZContract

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

variable {b' v : ℝ} {J : Step G}

structure Cell (Γ : Finset (CharG G)) (r L H ρ : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1
  reg : size Γ ≤ L^3 → Fine Γ r H ρ

structure Window (Γ : Finset (CharG G)) (a L H ρ R w r : ℝ) (m : ℕ) : Prop where
  span : Span a L H ρ m
  rank : size Γ ≤ L^3
  parent : Fine Γ R H ρ
  inner : Fine Γ w H ρ
  mid : w ≤ R/H
  cost : Paid R w (21*log a)
  reg : Reg (together Γ m) r
  small : r+r ≤ w/H
  extra : Paid w r (21*log a)

namespace Span
variable (hS : Span a L H ρ m)
include hS

lemma window_cost (hr : 0 ≤ r) (hw : r/(3*H)/2 ≤ w) :
    Paid r w (21*log a) := by
  have hp := hS.hp
  have hw' : 0 ≤ w := (by positivity : (0:ℝ) ≤ r/(3*H)/2).trans hw
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)] at hw
  have h : 6*H ≤ exp (21*log a) := by
    rw [show (21:ℝ)=(21:ℕ) by norm_num,exp_nat_mul,exp_log hS.ap,hS.high,pow_succ' a 20]
    exact mul_le_mul_of_nonneg_right (by linarith only [hS.big] : (6:ℝ) ≤ a) (pow_nonneg hS.ap.le 20)
  unfold Paid
  linarith only [hw,mul_le_mul_of_nonneg_right h hw']

lemma subradius (hr : 0 < r) (hc : r ≤ 1) :
    0 < r/(3*H) ∧ r/(3*H) ≤ 1 ∧ r/(3*H)+r/(3*H) ≤ r/H := by
  have hp := hS.hp
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hc,hS.ho]),?_⟩
  field_simp
  linarith only

lemma window (hd : size Γ ≤ L^3) (hr : Fine Γ R H ρ) :
    ∃ w r, Window Γ a L H ρ R w r m := by
  obtain ⟨h₁,h₂,h₃⟩ := hS.subradius hr.pos hr.cap
  obtain ⟨w,hw,hw',hf⟩ := hS.finer hd h₁ h₂
  obtain ⟨h₄,h₅,h₆⟩ := hS.subradius hf.pos hf.cap
  obtain ⟨r,hs,hs',hg⟩ := regularize (together Γ m) h₄ h₅
  exact ⟨w,r,hS,hd,hr,hf,by linarith only [h₁,h₃,hw'],hS.window_cost hr.pos.le hw,hg,
    by linarith only [hs',h₆],hS.window_cost hf.pos.le hs⟩

lemma choose_cell (Γ : Finset (CharG G)) (hr : 0 < r) (hc : r ≤ 1) :
    ∃ v, r/2 ≤ v ∧ v ≤ r ∧ Cell Γ v L H ρ := by
  by_cases hd : size Γ ≤ L^3
  · obtain ⟨v,hv,hv',hf⟩ := hS.finer hd hr hc
    exact ⟨v,hv,hv',hf.pos,hf.cap,fun _ => hf⟩
  exact ⟨r,by linarith only [hr],le_rfl,hr,hc,fun h => False.elim (hd h)⟩

end Span

end CZ
end FourTerm
