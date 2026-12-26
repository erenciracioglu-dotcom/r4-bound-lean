module

public import FourTermBound.DVCZFine
public import FourTermBound.DVCZAlternative
public import FourTermBound.DVCZLaw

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

structure Span (a L H ρ : ℝ) (m : ℕ) : Prop where
  scale : Scale L a
  big : 10^450 ≤ a
  high : H = a^20
  copies : 0 < m
  size_m : (m:ℝ) ≤ a
  save : ρ = 1/(10^25 * (m:ℝ))

namespace Span
variable (hS : Span a L H ρ m)
include hS

lemma one : 1 ≤ a := by linarith only [hS.scale.big]
lemma ap : 0 < a := hS.scale.pos
lemma mo : 1 ≤ (m:ℝ) := by exact_mod_cast hS.copies
lemma mp : 0 < (m:ℝ) := by exact_mod_cast hS.copies
lemma pos : 0 < ρ := by rw [hS.save]; have := hS.mp; positivity
lemma tiny : ρ ≤ 1/10000 := by
  rw [hS.save]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hS.mo])
lemma width : 10^450 ≤ H := by
  rw [hS.high]
  exact hS.big.trans (le_self_pow₀ hS.one (by decide))
lemma hp : 0 < H := by linarith only [hS.width]
lemma ho : 10 ≤ H := by linarith only [hS.width]
lemma six : L^3 = a^6 := by rw [← hS.scale.sq,← pow_mul]
lemma order_bound (p q : ℕ) (hp : p < q) : 10^450*a^p ≤ a^q := by
  have hv := pow_le_pow_right₀ hS.one hp
  rw [pow_succ'] at hv
  exact (mul_le_mul_of_nonneg_right hS.big (pow_nonneg hS.ap.le _)).trans hv

omit [Fintype G] in
lemma rank (hr : size Γ ≤ L^3) : m*size Γ ≤ a^7 := by
  rw [hS.six] at hr
  rw [show a^7=a*a^6 by ring]
  exact mul_le_mul hS.size_m hr (size_nonneg _) hS.ap.le

omit [Fintype G] in
lemma gaps (hr : size Γ ≤ L^3) : 4*(100/ρ+1)*(size Γ+1) ≤ H := by
  have hr' : size Γ+1 ≤ 2*a^6 := by
    rw [hS.six] at hr
    linarith only [hr,one_le_pow₀ hS.one (n:=6)]
  have hf : 4*(100/ρ+1) ≤ 10^29*a := by
    rw [hS.save,div_div_eq_mul_div,div_one]
    linarith only [hS.size_m,hS.one]
  rw [hS.high]
  apply le_trans (mul_le_mul hf hr' (by have := size_nonneg Γ; positivity)
    (by have := hS.ap; positivity))
  linarith only [hS.order_bound 7 20 (by decide),pow_nonneg hS.ap.le 7]

omit [Fintype G] in
lemma tensor_slack (hr : size Γ ≤ L^3) : 1/H ≤ slack (together Γ m) := by
  apply one_div_le_one_div_of_le
  · unfold countSteps
    positivity
  have hh := (together_card Γ m).trans (hS.rank hr)
  unfold countSteps
  push_cast
  unfold size at hh
  rw [hS.high]
  linarith only [hh,hS.order_bound 7 20 (by decide),one_le_pow₀ hS.one (n:=7)]

lemma finer (hd : size Γ ≤ L^3) (hr : 0 < r) (hc : r ≤ 1) :
    ∃ v, r/2 ≤ v ∧ v ≤ r ∧ Fine Γ v H ρ :=
  fine Γ hr hc hS.pos hS.hp (hS.gaps hd)

end Span

end CZ
end FourTerm
