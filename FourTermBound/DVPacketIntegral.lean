module

public import FourTermBound.DVPacketMean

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

variable (R : Pt A.a → Vec A.a → ℝ)

variable (hd : H.Rows) (ha : H.Aligned) {v v' : Vec d}

variable {F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ}

variable {a'} (hf : H.SectionTest q a' F)
  (x : Pt I.n) (Y₁ : Vec I.n) (u₁ : Pt A.a)


open CX DM.Joint

include hf
lemma exact_cont : Continuous (exactMean A q F x) := by
  unfold exactMean avg
  apply Continuous.div_const
  apply continuous_finsetSum
  intro m _
  have h : LipschitzWith ⟨exp (P p)*4^A.a,by positivity⟩ (fun Y => ∫ z, F x Y m z) := by
    apply LipschitzWith.of_dist_le_mul
    intro Y Y'
    have hi (X : Vec I.n) : (∫ z, F x X m z) =
        ∫ z in Reindex.box2 A.a, F x X m z := by
      rw [← integral_indicator (show MeasurableSet (Reindex.box2 A.a) from measurableSet_Icc)]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Reindex.box2 A.a
      · rw [Set.indicator_of_mem hz]
      rw [Set.indicator_of_notMem hz]
      exact not_ne_iff.mp (mt ((hf.fiber x X).contained m z) hz)
    change dist (∫ z, F x Y m z) (∫ z, F x Y' m z) ≤ exp (P p)*4^A.a * dist Y Y'
    rw [dist_eq_norm,hi,hi,← integral_sub ((hf.fiber x Y).int m).integrableOn
      ((hf.fiber x Y').int m).integrableOn,mul_right_comm (exp (P p)),← Reindex.box2_size A.a]
    apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    intro z _
    rw [Real.norm_eq_abs]
    apply hf.move _ _ _ _ _ (Matches.same _ _) dist_nonneg
    intro i
    rw [← Real.norm_eq_abs,← Pi.sub_apply,dist_eq_norm]
    exact norm_le_pi_norm _ _
  exact h.continuous

include call hd ha

theorem packet_integral (hp : 0 < q) (hs : (q:ℝ) ≤ exp (P p)) :
    DM.Joint.Integral U.W (Reindex.mixture γ (DQ.cube A.a q))
      (H.placeShift q) (H.observed a' F) (H.opened q F) where
  inside _ := plus (J.axes.inside _) (J.axes.inside _)
  shift x Y _ hz := (H.packet_mean call hd ha hf x Y hp hs hz).1

lemma mesh_cost (hp : 0 < q) (hs : (q:ℝ) ≤ exp (P p)) :
    |independentMean q (H.opened q F) - independentMean q (exactMean A q F)| ≤
      exp (P p)*exp (-(900*P p))*4^A.a := by
  let := Reindex.mixture_prob γ (DQ.cube_nonempty A.a hp)
  have hj := H.observed_joint call hd ha hf
  have hi := H.packet_integral call hd ha hf hp hs
  have he (x Y) := (H.packet_mean call hd ha hf x Y hp hs
    (v:=0) (by intro i; simp [rowValue])).2
  have h₁ (x) : Integrable (H.opened q F x) (cubeLaw I.n) :=
    Integrable.of_bound (hi.cont hj x).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hi.cap hj x Y))
  have h₂ (x) : Integrable (exactMean A q F x) (cubeLaw I.n) :=
    Integrable.of_bound (H.exact_cont hf x).aestronglyMeasurable
      (exp (P p^8)+(exp (P p)*exp (-(900*P p))*4^A.a))
      (Filter.Eventually.of_forall fun Y => by
        rw [Real.norm_eq_abs]
        have h := he x Y
        have hh := hi.cap hj x Y
        rw [abs_le] at h hh ⊢
        constructor <;> linarith only [h.1,h.2,hh.1,hh.2])
  have h₃ := Expected.mean (DQ.cube I.n q) fun x _ => Expected.start (h₁ x)
  have h₄ := Expected.mean (DQ.cube I.n q) fun x _ => Expected.start (h₂ x)
  rw [independentMean,independentMean,← integral_sub h₃.finite h₄.finite,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=exp (P p)*exp (-(900*P p))*4^A.a) _).trans
  · simp
  filter_upwards with Y
  rw [Real.norm_eq_abs,← avg.sub]
  exact avg.abs_le (DQ.cube_nonempty _ hp) fun x _ => he x Y
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
