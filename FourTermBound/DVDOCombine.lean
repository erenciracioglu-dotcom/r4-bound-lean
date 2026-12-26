module

public import FourTermBound.DVDOEnvelope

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

variable {F : ActualTable A j → Table I.n j → ℝ} {W : Table I.n j → ℝ}

include call in
theorem smooth_product (hb : B p ≤ b) (hx : In (rows (combine x y₀)) A.box.sites)
    (h : passes D hj b x) (hw : Envelope A b (modulus x) W) :
    SmoothWeight A b (modulus x) (combined hj x y₀ W) := by
  have hl := A.big.trans hb
  refine ⟨(modulus_cap h).trans ?_,?_,?_,?_⟩
  · exact exp_monotone (by linarith only [power_step hl (by decide : 4 < 6),one_le_pow₀ (by linarith only [hl] : 1 ≤ b) (n:=4)])
  · intro Z hz
    rw [combined,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (spatial_cap call hb hx h Z) (hw.cap Z hz) (abs_nonneg _) (exp_pos _).le).trans
      (two_cost hl (by decide) (by decide))
  · intro Z hz hn
    exact hw.support Z hz (fun he => hn (by simp [combined,he]))
  intro Z hz Z' hz' hc hc' hm r hr hs he
  rw [combined,combined,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact product_lip hl (spatial_cap call hb hx h _) (hw.cap _ hz') hr
    (spatial_lip call hb hx h hr hm hs) (hw.lip _ hz _ hz' hc hc' hm r hr he)

lemma multiply_close (hb : 100 ≤ b) {a b' c d : ℝ} (ha : |a| ≤ exp (b^15))
    (hd : |d| ≤ exp (b^20)) (he : |a-c| ≤ exp (-(b^70))) (hf : |b'-d| ≤ exp (-(b^60))) :
    |a*b'-c*d| ≤ exp (-(b^40)) := by
  rw [show a*b'-c*d = a*(b'-d)+(a-c)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul ha hf (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul he hd (abs_nonneg _) (exp_pos _).le)).trans
  rw [mul_comm (exp (-(b^70)))]
  exact (add_le_add (error_cost hb (by decide : 15 < 60) (by decide : 50 < 60))
    (error_cost hb (by decide : 20 < 70) (by decide : 50 < 70))).trans
    (two_errors hb (by decide) (by decide))

def rawWeight (x : LongTable A j) (F : ActualTable A j → Table I.n j → ℝ)
    (Z : Table I.n j) (y : ActualTable A j) : ℂ := ↑(area (combine x y) Z*F y Z)

lemma actual_inside (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (hy : y ∈ cubes j (actual (A:=A) V)) :
    In (rows (combine x y)) A.box.sites :=
  fun s => hv.subset (mem_cubes.mp (valid hx hy) s)

theorem close_weight (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V))
    (h : passes D hj b x) (hp : Projection call V b Φ x y₀ F W)
    (hy : y ∈ cubes j (actual (A:=A) V)) (he : pattern x y = pattern x y₀)
    (hz : Z ∈ siteCubes I j) :
    ‖rawWeight x F Z y-combined hj x y₀ W Z‖ ≤ exp (-(b^40)) := by
  have hi := actual_inside hv hx hy
  rw [rawWeight,combined,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact multiply_close (A.big.trans hb) (area_cap call hb hE hi h Z)
    (hp.regular.cap Z hz) (area_close call hb hE hi h he Z) (hp.close _ hy he _ hz)

end LiftLaw
end DN
end FourTerm
