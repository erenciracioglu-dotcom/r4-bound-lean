module

public import FourTermBound.DVGridUnfolding
public import FourTermBound.DVJointEquidistribution
public import FourTermBound.DVSiteArgument
public import FourTermBound.DVPrefactor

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

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (a' : Axis A → ℤ) (v : Vec d)

def ordering : γ ⊕ β ≃ Fin A.a := Equiv.ofBijective _ H.equiv

def near (v : Vec d) : Pt d := fun i => nearest (v i)

def pieces (A : Chart p w U) (a' : Axis A → ℤ) (l : β → ℤ) : Sheets A β → ℤ :=
  Sum.elim l (Sum.elim (fun _ => 0) a')

def gridPart (G : J.Geometry (Sheets A β)) (v : Vec d) (i : β) :=
  G.code.digit (near v) (.inl i)

def marked (G : J.Geometry (Sheets A β)) (a' : Axis A → ℤ) (v : Vec d) :=
  pieces A a' (gridPart G v) = G.code.digit (near v)

def modPart (v : Vec d) : Pt A.a :=
  Reindex.join H.ordering (-G.code.label (near v)) (gridPart G v)

def realPart (v : Vec d) : Vec A.a :=
  Reindex.join H.ordering (J.axes.coords (v - lift (near v))) (scaled H.large.size (gridPart G v))

def packet (R : Pt A.a → Vec A.a → ℝ) (a' : Axis A → ℤ) (v : Vec d) : ℝ :=
  if marked G a' v then A.μ⁻¹ * Lottery.discreteScale A * R (H.modPart v) (H.realPart v) else 0

def aligns (G : J.Geometry (Sheets A β)) (a' : Axis A → ℤ) (v : Vec d) (l : β → ℤ) :=
  J.axes.coords v + G.code.drift (lift (pieces A a' l))

def alongM (J : Presentation A γ (Tickets A β)) (t : γ → ℝ) :=
  J.axes.embed (J.M.mulVec t)

def placed (v : Vec d) (u : Pt A.a) (t : γ → ℝ) :=
  v + alongM J t + alongM J (lift (Reindex.first H.ordering u))

lemma placement (u : Pt A.a) (t : γ → ℝ) (hv : U.W.mem v) :
    U.W.mem (H.placed v u t) :=
  DM.Joint.plus (DM.Joint.plus hv (J.axes.inside _)) (J.axes.inside _)

lemma locate (u : Pt A.a) (t : γ → ℝ) (l : β → ℤ) (h : γ → ℤ) :
    G.code.base (H.placed v u t) (pieces A a' l) (h-Reindex.first H.ordering u) =
      J.M.mulVec (t + lift h) + aligns G a' v l := by
  have hs : lift (h-Reindex.first H.ordering u) = lift h - lift (Reindex.first H.ordering u) := by
    ext i
    simp [lift]
  rw [Code.base,placed,alongM,alongM,map_add,map_add,J.axes.left,J.axes.left,hs,
    mulVec_sub,mulVec_add,aligns]
  abel

lemma packet_factor :
    |J.M.det| * (∏ i, H.large.size i)⁻¹ = A.μ⁻¹ * Lottery.discreteScale A := by
  have hh := (prod_pos (s:=univ) (f:=H.large.size) (fun i _ => H.large.size_pos i)).ne'
  rw [H.volume,mul_comm (∏ i, H.large.size i),← mul_assoc, mul_assoc, mul_inv_cancel₀ hh,mul_one]
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
