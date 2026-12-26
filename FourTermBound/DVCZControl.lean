module

public import FourTermBound.DVCZMixture

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AIControl, AIAccuracy to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {a s L r : ℝ} {Γ : Finset (CharG G)}

theorem control (sc : Scale L a) (ha : 10^450 ≤ a) (rk : rankOK Γ (a^12)) (hr : Reg Γ r) (hs : 1 ≤ s)
    (hL : s ≤ L) {Z : Finset G} (hz : Z.Nonempty) (sub : Z ⊆ ball Γ r)
    (cost : Paid (size (ball Γ r)) (size Z) (maxCost L s)) :
    ∃ Λ : Finset (CharG G), ∃ v, Reg (Γ ∪ Λ) v ∧ size Λ ≤ increment L*max 1 (s/2) ∧
      Paid r v (8000*log a) ∧ ApproxSpec Z (ball (Γ ∪ Λ) v) := by
  obtain ⟨m,hm,lim,upper,p⟩ := num_characters sc ha hs hL
  obtain ⟨w,hw⟩ := narrow (Moving.wider sc) rk hr
  obtain ⟨u,hu⟩ := narrow (Moving.wider sc) rk hw.reg
  have room := ball_room (m:=m) (s:=w) (t:=r+slack Γ*r) sub
    (add_le_add le_rfl (hw.small _ (by linarith only [hm,p])))
  have price : Paid (size (ball Γ (r+slack Γ*r))) (size Z) (maxCost L s+2) := by
    have x : Paid (size (ball Γ (r+slack Γ*r))) (size (ball Γ r)) 2 :=
      Paid.by_factor (size_nonneg _) hr.up (by norm_num)
    rw [add_comm _ (2:ℝ)]
    exact x.trans cost
  have q : (m:ℝ)*u ≤ 1/100000 := by
    have g := hu.small _ p
    linarith only [g,mul_le_mul_of_nonneg_right (slack_small Γ) hw.reg.pos.le,hw.reg.cap]
  obtain ⟨Λ,hΛ,c⟩ := local_chang hr.plus hw.reg.ne hz room price lim hu.reg.pos.le hm q
  obtain ⟨v,h1,h2,vreg⟩ := regularize (Γ ∪ Λ) hu.reg.pos hu.reg.cap
  refine ⟨Λ,v,vreg,hΛ.trans upper,?_,?_⟩
  · have payment : Paid u v (log a) := by
      rw [Paid,exp_log sc.pos]
      linarith only [mul_le_mul_of_nonneg_right sc.big vreg.pos.le,h1,vreg.pos]
    exact ((hw.cost.trans hu.cost).trans payment).relax vreg.pos.le (by
      rw [log_pow]
      norm_num
      linarith [sc.log_nn])
  intro χ b x hx
  have f : v ≤ slack Γ*w := by linarith only [hu.gap (Moving.wider sc),h2,hu.reg.pos]
  exact c x (mem_ball.mp (ball_reduce subset_union_right h2 hx))
    (hw.reg.base (ball_reduce subset_union_left f hx)) χ b
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G] {Γ : Finset (CharG G)}
variable {r u e a : ℝ} {Z : Finset G}

lemma increase_accuracy (reg : Reg Γ r) (approx : ApproxSpec Z (ball Γ r))
    (ha : 10^80 ≤ a) (rate : 1 ≤ 10^13*a^2*e) (pos : 0 < e) :
    ∃ v, Reg Γ v ∧ Paid r v (5*log a) ∧ ∀ V ⊆ ball Γ v, V.Nonempty → Accurate Z V e := by
  have pa : 0 < a := by linarith
  have rp := reg.pos
  have bs : 2 ≤ a := by linarith
  have bp : 0 < r/a^4 := by positivity
  have bs2 : 1 ≤ a^4 := one_le_pow₀ (by linarith)
  obtain ⟨v,h1,h2,vreg⟩ := regularize Γ bp
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [bs2,reg.cap]))
  refine ⟨v,vreg,?_,fun V hV hn => accurate hn ?_⟩
  · rw [Paid,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log pa]
    have h3 : r ≤ 2*v*a^4 := (div_le_iff₀ (by positivity)).mp (by linarith only [h1])
    linarith only [h3,mul_le_mul_of_nonneg_right bs (mul_pos vreg.pos (pow_pos pa 4)).le]
  intro χ spec x hx
  obtain ⟨m,_,l,w⟩ := ceil_cost (b:=1) (a:=a^4/2) (by norm_num) (by linarith only [pow_le_pow_left₀ (by norm_num) bs 4])
  rw [mul_one] at l w
  refine improve χ m ?_ ?_
  · intro i hi
    have m1 : (i:ℝ) ≤ a^4 := by linarith only [w, show (i:ℝ) ≤ m from Nat.cast_le.mpr hi]
    have m2 : (i:ℝ)*v ≤ r := by
      linarith only [mul_le_mul_of_nonneg_right m1 vreg.pos.le,
        (le_div_iff₀ (by positivity)).mp h2]
    exact approx χ (by linarith) _ (ball_mono _ m2 (multiple (hV hx) i))
  · have z : 10^13*a^2 ≤ (m:ℝ) := by
      linarith only [l,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha 2) (sq_nonneg a),sq_nonneg a]
    exact rate.trans (mul_le_mul_of_nonneg_right z pos.le)
end

end ShiftRoth.Pair.Optimize.Levels.Strong
