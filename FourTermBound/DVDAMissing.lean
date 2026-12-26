module

public import FourTermBound.AIGain

@[expose] public section

noncomputable section
namespace FourTerm.DA
open Finset Real ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize.Levels
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
variable {G : Type} [Fintype G] [AddCommGroup G]
  {Γ Λ : Finset (CharG G)} {a b L r t u α s v : ℝ} {E A C X Y : Finset G}

/-- Adapt the local increment of AI to a set of missing sums.
The two regular windows now have the same characters. -/
theorem missing_gain (sc : Scale L a) (bigA : 10^450 ≤ a) (rk : rankOK Γ (a^12))
    (reg : Reg Γ r) (thin : Thin Γ (a^12) r u)
    (ha : A.Nonempty) (sub : A ⊆ ball Γ r)
    (hc : C.Nonempty) (subc : C ⊆ ball Γ u)
    (α : exp (-L) ≤ size A/size (ball Γ r))
    (γ : exp (-L) ≤ size C/size (ball Γ u))
    (few : size (ball Γ r)*ShiftRoth.avg C (sumK (mass A)) ≤ 1/2) :
    ∃ s, 1 ≤ s ∧ s ≤ 3*L ∧ ∃ Λ : Finset (CharG G), ∃ v, Reg Λ v ∧
      size Λ ≤ size Γ + increment L*s ∧ Paid r v (20000*s*log a) ∧
      ∃ x, (1001/1000)*exp (s/100) ≤
        size (ball Γ r)*ShiftRoth.avg (ball Λ v) (fun y => mass A (x+y)) := by
  have reg' := thin.reg
  obtain ⟨w,hw⟩ := narrow (Moving.wider sc) rk reg'
  obtain ⟨q,hq⟩ := narrow (Moving.wider sc) rk hw.reg
  have geo := one_path sc hw.reg hq
  have aux : ball Γ w ⊆ ball Γ u := ball_mono _ hw.le
  have hu := thin.reg.pos
  have uw := hw.reg.pos
  have inc : ∀ d ∈ C, ∀ y ∈ A, d-y ∈ ball Γ (r+slack Γ*r) := by
    intro d hd y hy
    exact ball_sub (subc hd) (sub hy) (by linarith only [thin.gap (Moving.wider sc),hu])
  have pad : ∀ x ∈ ball Γ w, ∀ y ∈ ball Γ w, ∀ t ∈ A, (x-y)+t ∈ ball Γ (r+slack Γ*r) := by
    intro x hx y hy t ht
    exact ball_add (ball_sub (aux hx) (aux hy) le_rfl) (sub ht) (by linarith only [thin.gap (Moving.wider sc),hu])
  have guard : ∀ x ∈ ball Γ w, ∀ y ∈ ball Γ w, ∀ z ∈ C, z-(x-y) ∈
      ball Γ (u+slack Γ*u) := by
    intro x hx y hy z hz
    exact ball_sub (subc hz) (ball_sub hx hy le_rfl) (by linarith only [hw.gap (Moving.wider sc),uw])
  have hb := size_pos.mpr reg.ne
  have out := few_to_found ha reg.plus hc reg'.plus sc bigA hb reg.padded_fraction α geo
    hw.reg.ne (by simp) hw.reg.up inc
    pad guard (reg'.padded_price sc γ) few
  obtain ⟨s,hs,hL,Λ,v,hv,card,cost,gain⟩ := found_gain sc bigA rk hq.reg out
  refine ⟨s,hs,hL,Λ,v,hv,card,?_,gain⟩
  apply (((thin.cost.trans hw.cost).trans hq.cost).trans cost).relax hv.pos.le
  rw [log_pow]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hs sc.log_nn,sc.log_nn]

end FourTerm.DA
