module

public import FourTermBound.DVSiteToSoft
public import FourTermBound.DVSplitBands
public import FourTermBound.DVDropTaper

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

variable (V : Reader I.n d q (b^20000)) (a' : Axis A → ℤ)

open Segment
variable (S : Segment A b) (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

variable (h : RealSize p A.a) (Z : S.Smooth R (b^1800)) (W : DQ.Branch (S.raw R))
  {Y₁ Y₂ : Vec I.n} {y₁ y₂ : Vec A.a} {s₁ : ℝ}

variable {Q : ℕ} (h₁ : q ∣ Q) (h₂ : modulusOf S R W ∣ Q)
variable (he : b^60000 ≤ E p) (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support)

variable (hm : q ∣ cover p w) (hq : 0 < q) (hl : (q:ℝ) ≤ exp (b^20000))
open DM.Joint

open CX
variable (Y₀ : Vec I.n) (x₁ : Pt I.n) (m₁ : Pt A.a)


open DS
variable (r₀ : Vec (I.n+32))

def timeTest (z : Vec A.longs) :=
  avg (S.raw R).inputs.support (H.integrand V S R u v (S.bands.param z))

lemma timeTest_int : Integrable (H.timeTest V S R u v) (cubeLaw A.longs) := by
  have hu : Continuous S.bands.param := by unfold Band.param; fun_prop
  apply Plane.cube_integrable
  · unfold timeTest avg
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ => (H.integrand_cont V S R i u v).comp hu
  intro z
  exact avg.abs_le (S.raw R).inputs.present fun _ _ => H.scan_cap _ _ _ _ _ _

lemma inner_read :
    (∫ t, H.timeTest V S R u v (Fin.append r₀ t) ∂cubeLaw (rest p A.a)) =
      H.full V S R u v (atFirst R S r₀) := by
  unfold timeTest integrand
  simp only [position_append,real_append]
  exact (Expected.mean (S.raw R).inputs.support fun z _ => Expected.start
    (H.scan_integrable V S R u v (atFirst R S r₀)
      ((S.raw R).site z u v) ((S.raw R).output z u v))).value

lemma on_space :
    H.oneIdeal V S R u v = ∫ x, H.full V S R u v (atFirst R S x) ∂cubeLaw (I.n+32) := by
  change (∫ z, H.timeTest V S R u v z ∂cubeLaw ((I.n+32)+rest p A.a)) = _
  rw [split_times (n:=I.n+32) (m:=rest p A.a) (F:=H.timeTest V S R u v)
    (H.timeTest_int V S R u v)]
  simp only [H.inner_read]

lemma two_parts :
    H.oneIdeal V S R u v =
      ∫ e, ∫ s, H.full V S R u v ((S.plane R).image s e) ∂cubeLaw I.n ∂cubeLaw 32 := by
  rw [H.on_space]
  have hi : Integrable (fun x => H.full V S R u v (atFirst R S x)) (cubeLaw (I.n+32)) :=
    Plane.cube_integrable _ ((H.full_cont V S R u v).comp (first_cont R S))
      (fun x => H.full_cap V S R u v _)
  rw [split_times_rev hi]
  simp only [at_append]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
