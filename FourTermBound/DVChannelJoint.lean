module

public import FourTermBound.DVPartsBudget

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

def exactFactor (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :=
  assembled A Z (G.exactMass D hj x y Z)

def commonFactor (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :=
  assembled A Z (G.model D hj x y Z)

include call in
theorem regular (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ)
    (h : passes D hj b x) (hi : In (rows (combine x y)) A.box.sites) :
    Envelope A b (modulus x) (G.commonFactor D hj x y) := by
  have hc (Z : Table I.n j) (i) : |G.model D hj x y Z i| ≤ exp (b^10) :=
    (G.model_cap call hb hE h hi Z i).trans (increase (A.big.trans hb) (by decide : 9 ≤ 10))
  refine ⟨fun Z _ => assembled_cap call hb hj hμ (hc Z) Z,
    fun _ _ hv => assembled_support call hv,?_⟩
  intro Z hz Z' hz' hn hn' he r hr hm
  exact assembled_lip call hb hj hμ (hc Z) (hc Z') hz hn hz' hn' hr hm
    (G.model_lip call hb hE h hi he hr hm)

include call in
theorem joint_error (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ)
    (h : passes D hj b x) (hi : In (rows (combine x y)) A.box.sites)
    (hp : In (rows (combine x y₀)) A.box.sites) (he : pattern x y = pattern x y₀)
    (hz : Z ∈ siteCubes I j) :
    |G.exactFactor D hj x y Z - G.commonFactor D hj x y₀ Z| ≤ exp (-(b^60)) := by
  by_cases hn : Near A Z
  · exact assembled_close call hb hj hμ (G.exact_cap call hb hE h hi hz hn)
      (fun i => (G.model_cap call hb hE h hp Z i).trans
        (increase (A.big.trans hb) (by decide : 9 ≤ 10))) Z
      (G.exact_close call hb hE h hi he hz hn)
  have hv (L : Vec A.a) : assembled A Z L = 0 :=
    Classical.byContradiction fun hs => hn (assembled_near call hs)
  rw [exactFactor,commonFactor,hv,hv,sub_zero,abs_zero]
  exact (exp_pos _).le

end Kinds
end LiftLaw
end DN
end FourTerm
