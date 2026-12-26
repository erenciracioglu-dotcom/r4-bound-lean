module

public import FourTermBound.DVDOActualMass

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

variable {y₀ : ActualTable A j}

def area (X : Table A.total j) (Z : Table I.n j) :=
  (siteCubes I j).card * spatialProb X Z

lemma area_eq (X : Table A.total j) (Z : Table I.n j) :
    area X Z = ratio I j * ((I.sites.card:ℝ)^Fintype.card (Var j) * spatialProb X Z) := by
  have hh : (I.sites.card:ℝ) ≠ 0 := by exact_mod_cast I.card_pos.ne'
  rw [area,ratio,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hh)]

lemma error_cost (hb : 100 ≤ b) {i k l : ℕ} (hi : i < k) (hl : l < k) :
    exp (b^i)*exp (-(b^k)) ≤ exp (-(b^l)) := by
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb hi,power_step hb hl,
    one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=k)]

include call in
theorem area_close (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hx : In (rows (combine x y)) A.box.sites) (h : passes D hj b x)
    (he : pattern x y = pattern x y₀) (Z : Table I.n j) :
    |area (combine x y) Z - spatialWeight hj x y₀ Z| ≤ exp (-(b^70)) := by
  obtain ⟨ε,hε,ht⟩ := spatial_formula call hb hE hx h Z
  have hh : area (combine x y) Z - spatialWeight hj x y₀ Z = maskPrice x y Z*ε := by
    rw [area_eq,ht,spatialWeight,← price_pattern h he,maskPrice,spatialPrice]
    split_ifs <;> ring
  rw [hh,abs_mul]
  exact (mul_le_mul (price_cap call hb h y Z) hε (abs_nonneg _) (exp_pos _).le).trans
    (error_cost (A.big.trans hb) (by decide) (by decide))

lemma add_price (hb : 100 ≤ b) {i l : ℕ} (hi : i < l) :
    exp (b^i)+1 ≤ exp (b^l) := by
  have ht := one_le_exp (show 0 ≤ b^i from pow_nonneg (by linarith only [hb]) _)
  have hu := power_step hb hi
  have he : exp (b^i)+1 ≤ exp (b^i)*exp (b^i) := by
    have h₁ : 2 ≤ exp (b^i) := by
      linarith only [add_one_le_exp (b^i),one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=i)]
    nlinarith only [h₁]
  apply he.trans
  rw [← exp_add,exp_le_exp]
  linarith only [hu,pow_nonneg (by linarith only [hb] : 0 ≤ b) i]

include call in
lemma area_cap (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hx : In (rows (combine x y)) A.box.sites) (h : passes D hj b x) (Z : Table I.n j) :
    |area (combine x y) Z| ≤ exp (b^15) := by
  have ht := area_close call hb hE hx h rfl Z
  have he : exp (-(b^70)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (pow_nonneg (by linarith only [A.big,hb]) _))
  have hh := (abs_sub_abs_le_abs_sub _ _).trans (ht.trans he)
  apply le_trans _ (add_price (A.big.trans hb) (by decide : 14 < 15))
  linarith only [hh,spatial_cap call hb hx h Z]

lemma site_cavg (X : Table A.total j) (G : Table I.n j → ℂ) :
    ∑ Z ∈ siteCubes I j, (spatialProb X Z:ℂ)*G Z =
      cavg (siteCubes I j) (fun Z => (area X Z:ℂ)*G Z) := by
  have hp : (((siteCubes I j).card:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (Count.present j (spatialBox I))).ne'
  simp only [area,Complex.ofReal_mul,cavg,mul_assoc,← mul_sum]
  rw [mul_comm,mul_div_cancel_right₀ _ hp]

end LiftLaw
end DN
end FourTerm
