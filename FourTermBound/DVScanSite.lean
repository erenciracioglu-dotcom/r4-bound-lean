module

public import FourTermBound.DVSiteArgument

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
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

variable (V : Reader I.n d q r) (a' : Axis A → ℤ)

def scan (Y : Vec I.n) (u : Vec A.a) (x : Pt I.n) (o : Pt A.a) :=
  V.value x (H.integerArg o a') (Y,H.realArg u a')

lemma scan_cap (Y : Vec I.n) (u : Vec A.a) (x : Pt I.n) (o : Pt A.a) :
    |H.scan V a' Y u x o| ≤ 1 := V.cap _ _ _

lemma scan_mod (Y : Vec I.n) (u : Vec A.a) {x x' : Pt I.n} {o o' : Pt A.a}
    (hx : Matches q x x') (ho : Matches q o o') :
    H.scan V a' Y u x o = H.scan V a' Y u x' o' :=
  congrFun (V.periodic _ _ _ _ hx (H.integer_mod ho a')) _

lemma scan_cont (x : Pt I.n) (o : Pt A.a) :
    Continuous fun z : Vec I.n × Vec A.a => H.scan V a' z.1 z.2 x o :=
  (V.cont _ _).comp (continuous_fst.prodMk ((H.real_cont a').comp continuous_snd))

include call hc in
lemma scan_lip {Y Y' : Vec I.n} {u u' : Vec A.a} {s : ℝ} (hs : 0 ≤ s)
    (hY : ∀ i, |Y i-Y' i| ≤ s) (hu : ∀ i, |u i-u' i| ≤ s)
    (x : Pt I.n) (o : Pt A.a) :
    |H.scan V a' Y u x o - H.scan V a' Y' u' x o| ≤ exp r*((1+2*d)*s) := by
  rw [add_mul,one_mul]
  exact V.close _ _ (by positivity) (fun i => (hY i).trans
    (le_add_of_nonneg_right (by positivity))) (fun i =>
      (H.real_close call hc a' hs hu i).trans (le_add_of_nonneg_left hs))

include call hd ha in
theorem scan_at {g : Pt I.n → ℝ} (hg : V.Realizes A g) {x : Pt I.n} (hx : x ∈ I.sites)
    {o : Pt A.a} (hm : ∀ i, readHeight A (A.deck i) x = o i)
    (ho : ∀ i, readHeight A (A.O i) x = 0) (hv : ∀ i, readHeight A (dual A i) x = a' i) :
    H.scan V a' (normalized I x) (mat A.row (normalizedError A x)) x o = g x := by
  rw [scan,H.integer_agrees (z:=height A x) hm ho hv,H.real_agrees call hd ha x ho hv]
  exact hg x hx

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
