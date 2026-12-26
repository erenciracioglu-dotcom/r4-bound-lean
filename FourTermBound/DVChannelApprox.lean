module

public import FourTermBound.DVChannelModel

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


variable {i : Fin A.a} {Y : ℝ}

namespace Kinds
variable (G : Kinds A) 

include call in
theorem per_output (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hz : Z ∈ siteCubes I j) (hn : Near A Z) (i) :
    ∃ ε : ℝ, |ε| ≤ exp (-(b^90)) ∧
      G.exactMass D hj x y Z i = G.fee x y Z i * (G.shape D hj x Z i + ε) := by
  rw [exactMass,shape]
  split
  · exact ⟨_,real_formula call i hb hE h hi (outputWord A i Z),by rw [add_sub_cancel]⟩
  next Y he =>
    obtain ⟨ε,hε,hh⟩ := large_formula call i hb hE h hi (G.size i Y he) (integerWord A (A.deck i) Z)
    refine ⟨ε,hε,?_⟩
    rw [hh,fee,latticeAt,he,large_word G he hz hn]
    simp only [charge,ite_mul,zero_mul]

include call in
theorem exact_close (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (he : pattern x y = pattern x y₀)
    (hz : Z ∈ siteCubes I j) (hn : Near A Z) (i) :
    |G.exactMass D hj x y Z i - G.model D hj x y₀ Z i| ≤ exp (-(b^80)) := by
  obtain ⟨ε,hε,hh⟩ := G.per_output call hb hE h hi hz hn i
  rw [hh,model,← G.identified h he Z i,mul_add,add_sub_cancel_left,abs_mul]
  apply (mul_le_mul (G.fee_cap hb h y Z i) hε (abs_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step (A.big.trans hb) (by decide : 80 < 90),
    pow_le_pow_right₀ (by linarith only [A.big,hb] : 1 ≤ b) (by decide : 5 ≤ 80),
    show 0 ≤ b^80 by positivity]

include call in
lemma exact_cap (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hz : Z ∈ siteCubes I j) (hn : Near A Z) (i) :
    |G.exactMass D hj x y Z i| ≤ exp (b^10) := by
  apply le_trans _ (shift_cost (A.big.trans hb) (by decide : 9 < 10))
  have hh := G.exact_close call hb hE h hi rfl hz hn i
  have he : exp (-(b^80)) ≤ exp (b^9) :=
    exp_monotone ((neg_nonpos.mpr (by positivity)).trans (pow_nonneg (by linarith only [A.big,hb]) _))
  linarith only [hh,he,G.model_cap call hb hE h hi Z i,
    abs_sub_abs_le_abs_sub (G.exactMass D hj x y Z i) (G.model D hj x y Z i)]

end Kinds
end LiftLaw
end DN
end FourTerm
