module

public import FourTermBound.DVSectionCover
public import FourTermBound.DVBandRead
public import FourTermBound.DVLoadAverage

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

def meanRead (Y : Vec I.n) (x : Pt I.n) (m : Pt A.a) :=
  ∫ t, H.scan V (actualSheet A u v) Y (R.D.out (S.paired.param t)) x m ∂cubeLaw (DS.rest p A.a)

lemma scan_integrable :
    Integrable (fun t => H.scan V (actualSheet A u v) Y₀ (R.D.out (S.paired.param t)) x₁ m₁)
      (cubeLaw (DS.rest p A.a)) := by
  have he : Continuous (fun t => R.D.out (S.paired.param t)) := by
    unfold Products.out Band.param
    fun_prop
  have hj := (H.scan_cont V (actualSheet A u v) x₁ m₁).comp
    ((continuous_const (y:=Y₀)).prodMk he)
  exact Integrable.of_bound hj.aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun t => (Real.norm_eq_abs _).trans_le (H.scan_cap _ _ _ _ _ _))

lemma meanRead_cap : |H.meanRead V S R u v Y₀ x₁ m₁| ≤ 1 := by
  rw [meanRead,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=1) _).trans
  · simp
  exact Filter.Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (H.scan_cap _ _ _ _ _ _)

lemma meanRead_cont : Continuous fun Y => H.meanRead V S R u v Y x₁ m₁ := by
  have hi : LipschitzWith ⟨exp (b^20000),(exp_pos _).le⟩
      (fun Y => H.meanRead V S R u v Y x₁ m₁) := by
    apply LipschitzWith.of_dist_le_mul
    intro Y Y'
    change dist (H.meanRead V S R u v Y x₁ m₁) (H.meanRead V S R u v Y' x₁ m₁) ≤
      exp (b^20000)*dist Y Y'
    rw [meanRead,meanRead,Real.dist_eq,← integral_sub
      (H.scan_integrable V S R u v Y x₁ m₁) (H.scan_integrable V S R u v Y' x₁ m₁),
      ← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C:=exp (b^20000)*dist Y Y') _).trans
    · simp
    filter_upwards with t
    rw [Real.norm_eq_abs,scan,scan]
    apply V.close _ _ dist_nonneg _ (fun i => by rw [sub_self,abs_zero];exact dist_nonneg)
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact hi.continuous

include hm in
lemma meanRead_period (x x' : Pt I.n) (m m' : Pt A.a)
    (hx : Matches (cover p w) x x') (hn : Matches (cover p w) m m') :
    H.meanRead V S R u v Y₀ x m = H.meanRead V S R u v Y₀ x' m' := by
  apply integral_congr_ae
  filter_upwards with t
  exact H.scan_mod V _ _ _ (hx.mod hm) (hn.mod hm)

theorem open_section :
    (∫ z, H.sectionValue V S R u v h Z W x₁ Y₀ m₁ z) =
      Z.spatial Y₀ * (if W.agree x₁ m₁ u v then H.meanRead V S R u v Y₀ x₁ m₁ else 0) := by
  by_cases ha : W.agree x₁ m₁ u v
  · let g := fun y => H.scan V (actualSheet A u v) Y₀ y x₁ m₁
    have hg : Measurable g := (H.scan_cont V _ x₁ m₁).measurable.comp
      (measurable_const.prodMk measurable_id)
    have hi := (R.D.mass_rule S.paired h S.room hg (fun _ => H.scan_cap _ _ _ _ _ _)).value
    simp only [sectionValue,ite_eq_left ha,mul_assoc,integral_const_mul]
    exact congrArg (Z.spatial Y₀ * ·) hi
  simp [sectionValue,ha]
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
