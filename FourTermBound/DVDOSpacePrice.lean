module

public import FourTermBound.DVDOVolume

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
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

def spatialPrice (x : LongTable A j) (y : ActualTable A j) :=
  ratio I j * ((linear (rows (combine x y))).range.index:ℝ)^I.n

def maskPrice (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :=
  if ∀ i, Z i ∈ (linear (rows (combine x y))).range then spatialPrice x y else 0

def spatialWeight (hj : j ≤ 3) (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :=
  maskPrice x y Z * siteWeight hj x Z

include call in
lemma price_cap (hb : B p ≤ b) (h : passes D hj b x) (y : ActualTable A j)
    (Z : Table I.n j) : |maskPrice x y Z| ≤ exp (b^6) := by
  have hl := A.big.trans hb
  have hh : 1 ≤ b := by linarith only [hl]
  have hn := call.dimension.trans hb
  rw [maskPrice]
  split
  · rw [spatialPrice,abs_mul,abs_of_pos (ratio_pos _ _),abs_of_nonneg (by positivity)]
    apply (mul_le_mul (ratio_bound hl hn hj)
      (pow_le_pow_left₀ (by positivity) (index_cost h y).2.1 _) (by positivity) (exp_pos _).le).trans
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 14*b^4)
    linarith only [hm,power_step hl (by decide : 5 < 6),pow_le_pow_right₀ hh (by decide : 2 ≤ 5),
      one_le_pow₀ hh (n:=5)]
  rw [abs_zero]
  exact (exp_pos _).le

lemma price_match (h : passes D hj b x) (y : ActualTable A j)
    (hm : ∀ s, matchesAt A (modulus x) (site (I:=I) Z s) (site (I:=I) Z' s)) :
    maskPrice x y Z = maskPrice x y Z' := by
  have he : (∀ i, Z i ∈ (linear (rows (combine x y))).range) ↔
      (∀ i, Z' i ∈ (linear (rows (combine x y))).range) :=
    forall_congr' fun i => (covers h y).1.modular (table_mod hm i)
  simp only [maskPrice,he]

lemma price_pattern (h : passes D hj b x) {y' : ActualTable A j}
    (he : pattern x y = pattern x y') (Z : Table I.n j) :
    maskPrice x y Z = maskPrice x y' Z := by
  simp only [maskPrice,spatialPrice,(pattern_lattices h he).1]

lemma two_cost (hb : 100 ≤ b) {i k l : ℕ} (hi : i < l) (hk : k < l) :
    exp (b^i)*exp (b^k) ≤ exp (b^l) := by
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb hi,power_step hb hk,one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=l)]

include call in
lemma spatial_cap (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (Z : Table I.n j) :
    |spatialWeight hj x y Z| ≤ exp (b^14) := by
  rw [spatialWeight,abs_mul]
  exact (mul_le_mul (price_cap call hb h y Z) (weight_cap call hb hx h Z)
    (abs_nonneg _) (exp_pos _).le).trans
    (two_cost (A.big.trans hb) (by decide : 6 < 14) (by decide : 13 < 14))

include call in
lemma spatial_lip (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (hr : 0 ≤ r)
    (hm : ∀ s, matchesAt A (modulus x) (site (I:=I) Z s) (site (I:=I) Z' s))
    (hz : ∀ s i, |normalized I (site (I:=I) Z s) i-normalized I (site (I:=I) Z' s) i| ≤ r) :
    |spatialWeight hj x y Z-spatialWeight hj x y Z'| ≤ exp (b^16)*r := by
  rw [spatialWeight,spatialWeight,price_match h y hm,← mul_sub,abs_mul]
  apply (mul_le_mul (price_cap call hb h y Z') (weight_lip call hb hx h hr hz)
    (abs_nonneg _) (exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_cost (A.big.trans hb) (by decide) (by decide)) hr

end LiftLaw
end DN
end FourTerm
