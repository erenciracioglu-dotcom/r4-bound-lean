module

public import FourTermBound.DVIdealCoordinates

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

open Segment
variable (S : Segment A b) (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

def integrand (y : Vec A.longs) (z : Pt A.longs) :=
  H.scan V (actualSheet A u v) (Ystar R y) (Pstar R y)
    ((S.raw R).site z u v) ((S.raw R).output z u v)

lemma integrand_cont : Continuous fun y => H.integrand V S R u v y s :=
  (H.scan_cont V _ _ _).comp ((Ystar_cont R).prodMk (Pstar_cont R))

lemma integrand_cyclic (y : Vec A.longs) :
    DQ.Cyclic q (H.integrand V S R u v y) := by
  intro x x' hx
  apply H.scan_mod
  · exact fun i => ((S.raw R).L i).mod_eval
      (DQ.args_mod hx (Matches.same _ _) (Matches.same _ _))
  exact fun i => ((S.raw R).P i).mod_eval
    (DQ.args_mod hx (Matches.same _ _) (Matches.same _ _))

def fee (p d : ℕ) (r : ℝ) := exp r*((1+2*d)*(10*B p))

include call hc in
theorem integrand_hybrid : Hybrid q (fee p d r) (H.integrand V S R u v) where
  cap _ _ := H.scan_cap _ _ _ _ _ _
  meas z := (H.integrand_cont V S R z u v).measurable
  cyclic := H.integrand_cyclic V S R u v
  near x y z t ht ht' hy hx := by
    rw [fee,mul_assoc,mul_assoc (1+_)]
    have hB := A.big
    have hh : 0 ≤ 10*B p*t := mul_nonneg (by linarith only [hB]) ht
    apply H.scan_lip call hc V _ hh
    · intro i
      exact (R.R.frame.atReal_close (x:=leading A x) (y:=leading A y)
        (s:=middle A x) (t:=middle A y) ht (fun _ => hx _) (fun _ => hx _) i).trans
        (le_mul_of_one_le_left ht (by linarith only [hB]))
    intro i
    exact R.D.out_close (x:=last A x) (y:=last A y) hB ht ht' (fun _ => hy _) (fun _ => hx _) i

def oneIdeal := S.ideal R (H.integrand V S R u v)

include call hc hd ha in
lemma individual {g : Pt I.n → ℝ} (hg : V.Realizes A g)
    (hx : R.R.site (paramSite A s u v) ∈ I.sites) (h : TracksAt R (paramSite A s u v)) :
    |g (R.R.site (paramSite A s u v)) - H.integrand V S R u v (atTime p s) s| ≤
      exp r*((1+2*d)*(4*B p^2*sigma p)) := by
  have he : (S.raw R).site s u v = R.R.site (paramSite A s u v) := funext (R.R.eval s u v)
  have h₀ : 0 < sigma p := exp_pos _
  have hb := A.big
  have h₁ : sigma p/25 ≤ 4*B p^2*sigma p := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hb]) h₀.le
  rw [← H.scan_at call hd ha V (actualSheet A u v) hg hx
    (o:=(S.raw R).output s u v) (fun i => (h.integer_output i).symm) h.omitZero h.actual,
    integrand,he,Ystar_time R s u v,Pstar_time R s u v]
  exact H.scan_lip call hc V _ (by positivity) (fun i => (h.space i).trans h₁) h.lift _ _

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
