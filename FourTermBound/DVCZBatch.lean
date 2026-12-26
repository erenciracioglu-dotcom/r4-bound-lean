module

public import FourTermBound.DVCZSpan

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

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

def copiesCount (t : ℝ) := ⌈16/t^2⌉₊
def factor (m : ℕ) := 10^1000 * (m:ℝ)^3
def width (L : ℝ) := (√L)^20
def discount (m : ℕ) := 1/(10^25*(m:ℝ))
def limit (m : ℕ) (L : ℝ) := 1/(10^524*(m:ℝ)^2*L^2)
def shrink (m : ℕ) := discount m/(10^534*(m:ℝ)^2)
def fee (m : ℕ) (L : ℝ) := shrink m/L^2
def height (L : ℝ) (m : ℕ) := L/(100*m)
def depth (u : ℝ) := 2*⌈100*u⌉₊

structure Batch (t v L : ℝ) (m k : ℕ) : Prop where
  pos : 0 < t
  small : t ≤ 1/100
  input : 1 ≤ v
  first : k = copiesCount t
  double : m = 2*k
  cost : L = factor m*v

namespace Batch
variable (h : Batch t v L m k)
include h

lemma kp : 0 < k := by
  rw [h.first,copiesCount]
  exact Nat.ceil_pos.mpr (by have := h.pos; positivity)
lemma mp : 0 < m := by rw [h.double]; have := h.kp; omega
lemma real_m : 0 < (m:ℝ) := by exact_mod_cast h.mp
lemma one_m : 1 ≤ (m:ℝ) := by exact_mod_cast h.mp
lemma twice : (m:ℝ) = 2*k := by rw [h.double]; push_cast; rfl
lemma balance : 16 ≤ (k:ℝ)*t^2 := by
  rw [h.first]
  exact (div_le_iff₀ (by have := h.pos; positivity : 0 < t^2)).mp (Nat.le_ceil _)

lemma inverse : 2/t ≤ (m:ℝ) := by
  rw [div_le_iff₀ h.pos,h.twice]
  have ht : t^2 ≤ t := by nlinarith only [h.pos,h.small,
    mul_le_mul_of_nonneg_left h.small h.pos.le]
  linarith only [h.balance,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k)]

lemma product : 1 ≤ (m:ℝ)^3*v := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_m) h.input

lemma huge : 10^1000 ≤ L := by
  rw [h.cost,factor,mul_assoc]
  exact le_mul_of_one_le_right (by norm_num) h.product

lemma many : 10^1000*(m:ℝ)^2 ≤ L := by
  rw [h.cost,factor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_right₀ h.one_m (by decide : 2 ≤ 3)).trans
    (le_mul_of_one_le_right (by positivity) h.input)

lemma room : 10^998*(m:ℝ) ≤ height L m := by
  rw [height,le_div_iff₀ (by have := h.real_m; positivity)]
  linarith only [h.many]

lemma hv : v ≤ height L m := by
  rw [height,le_div_iff₀ (by have := h.real_m; positivity),h.cost,factor]
  have he : (m:ℝ) ≤ (m:ℝ)^3 := le_self_pow₀ h.one_m (by decide)
  have hp : 0 ≤ v := by linarith only [h.input]
  linarith only [mul_le_mul_of_nonneg_right he hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp]

lemma lp : 0 < L := by linarith only [h.huge]

lemma span : Span (√L) L (width L) (discount m) m := by
  have ha : 10^450 ≤ √L := (le_sqrt (by norm_num) h.lp.le).mpr (by linarith only [h.huge])
  refine ⟨⟨by linarith only [ha],sq_sqrt h.lp.le⟩,ha,rfl,h.mp,?_,rfl⟩
  exact (le_sqrt (by positivity) h.lp.le).mpr
    (by linarith only [h.many,sq_nonneg (m:ℝ)])
end Batch

end CZ
end FourTerm
