module

public import FourTermBound.DVCZBatch
public import FourTermBound.DVCZDecision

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
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

namespace Batch
variable (h : Batch t v L m k)
include h

lemma high : 10^5 ≤ height L m := by linarith only [h.one_m,h.room]
lemma high_m : (m:ℝ) ≤ height L m := by linarith only [h.one_m,h.room]
lemma time : 2/t ≤ height L m := h.inverse.trans h.high_m
lemma height_id : 100*(m:ℝ)*height L m = L :=
  mul_div_cancel₀ _ (by have := h.real_m; positivity)
lemma up : height L m ≤ L :=
  div_le_self h.lp.le (by linarith only [h.one_m])

lemma room_density : 30*height L m ≤ L/m := by
  rw [le_div_iff₀ h.real_m]
  linarith only [h.height_id,h.lp]

omit h in
lemma power : 200*height L m ≤ (depth (height L m):ℝ) := by
  unfold depth
  push_cast
  linarith only [Nat.le_ceil (100*height L m)]

lemma short : (depth (height L m):ℝ) ≤ 202 * height L m := by
  have hh : 0 < height L m := by linarith only [h.high]
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*height L m)
  unfold depth
  push_cast
  linarith only [he,h.high]

lemma cost_mom : (k:ℝ)*depth (height L m)+1 ≤ 2000*L := by
  have he := h.height_id
  rw [h.twice] at he
  linarith only [he,mul_le_mul_of_nonneg_left h.short (Nat.cast_nonneg (α:=ℝ) k),h.huge]

lemma margin : Margin L (1/m) t k (depth (height L m)) := by
  refine ⟨h.pos,by linarith only [h.high,(power (L:=L) (m:=m))],even_two_mul _,h.kp,h.cost_mom,?_,h.balance⟩
  rw [mul_one_div,div_le_iff₀ h.real_m,h.twice]
  linarith only

lemma tune : Tune L (height L m) (discount m) t m k (depth (height L m)) := by
  refine ⟨h.margin,h.small,by rw [h.double]; omega,h.high,h.room_density,?_,?_,(power (L:=L) (m:=m))⟩
  · exact le_trans (div_le_div_of_nonneg_right (by norm_num) h.pos.le) h.time
  rw [discount,div_div_eq_mul_div,div_one]
  linarith only [h.room,h.one_m]

lemma spend : 4*L/width L ≤ t := by
  have hm := h.time.trans h.up
  have hh : 2*L^2 ≤ width L := by
    rw [width,show (20:ℕ) = 2*10 by decide,pow_mul,sq_sqrt h.lp.le]
    have ho : 1 ≤ L := by linarith only [h.huge]
    apply le_trans _ (pow_le_pow_right₀ ho (show 3 ≤ 10 by decide))
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith only [h.huge]) (sq_nonneg L)]
  rw [div_le_iff₀ h.span.hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh h.pos.le)
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ h.pos).mp hm) h.lp.le]
end Batch

end CZ
end FourTerm
