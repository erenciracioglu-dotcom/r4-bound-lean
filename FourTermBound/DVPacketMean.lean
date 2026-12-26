module

public import FourTermBound.DVTestMovement
public import FourTermBound.DVGridMixture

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


def opened (q : ℕ) (F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ)
    (x : Pt I.n) (Y : Vec I.n) :=
  avg (DQ.cube A.a q) fun u => ∫ z, Reindex.shifted H.ordering H.large.size (F x Y) u z

def exactMean (A : Chart p w U) (q : ℕ)
    (F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ) (x : Pt I.n) (Y : Vec I.n) :=
  avg (DQ.cube A.a q) fun u => ∫ z, F x Y u z

def placeShift (q : ℕ) (z : (γ → ℝ) × ↥(DQ.cube A.a q)) :=
  alongM J z.1 + alongM J (lift (Reindex.first H.ordering z.2.val))

include call

lemma price_mesh (hs : (q:ℝ) ≤ exp (P p)) (i) :
    (q:ℝ) ≤ exp (-(900*P p))*H.large.size i := by
  apply hs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.large.lower i) (exp_pos _).le)
  rw [← time_eq,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith only [call.high_P]

include hd ha hf

lemma placed_meas (hv : U.W.mem v) :
    Measurable fun t => H.observed a' F x Y₁ (H.placed v u₁ t) := by
  let h := H.observed_joint call hd ha hf
  let g : {z : Vec d // U.W.mem z} → ℝ := fun z => H.observed a' F x Y₁ z.val
  have hh : LipschitzWith ⟨exp (P p^8),(exp_pos _).le⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [Real.dist_eq]
    apply h.lip _ _ _ _ _ _ _ z.property z'.property dist_nonneg
      (Matches.same q _) (fun i => by rw [sub_self,abs_zero]; exact dist_nonneg)
    intro i
    refine ⟨0,?_⟩
    rw [Int.cast_zero,mul_zero,sub_zero,← Real.norm_eq_abs,← Pi.sub_apply,
      Subtype.dist_eq,dist_eq_norm]
    exact norm_le_pi_norm _ _
  have hc : Continuous fun t => H.placed v u₁ t :=
    (continuous_const.add (J.axes.embed.continuous_of_finiteDimensional.comp
      (continuous_const.matrix_mulVec continuous_id))).add continuous_const
  exact (hh.continuous.comp (hc.subtype_mk (fun t => H.placement v u₁ t hv))).measurable

theorem packet_mean (hp : 0 < q) (hs : (q:ℝ) ≤ exp (P p)) (hv : U.W.mem v) :
    Expected (Reindex.mixture γ (DQ.cube A.a q)) (fun z => H.observed a' F x Y₁
      (v + H.placeShift q z)) (H.opened q F x Y₁) ∧
    |H.opened q F x Y₁ - exactMean A q F x Y₁| ≤
      exp (P p)*exp (-(900*P p))*4^A.a := by
  let := Reindex.cube_prob γ
  let g := fun u t => H.observed a' F x Y₁ (H.placed v u t)
  have hm : ∀ u, Measurable (g u) := fun u => H.placed_meas call hd ha hf x Y₁ u hv
  have hc : ∀ u t, |g u t| ≤ exp (P p^3) := fun u t => H.observed_cap call hf _ _ _
  have hk : ∀ u ∈ DQ.cube A.a q, Integrable (g u) (MeasureTheory.volume.restrict (Cover.cube γ)) :=
    fun u _ => Integrable.of_bound (hm u).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hc u t)
  have hl := H.price_mesh call hs
  have hb := Reindex.unfolding H.ordering (aligns G a' v)
    J.det H.large.size_pos hp (hf.fiber x Y₁) hm (H.packet_trace call hv (hf.small x Y₁)) hk
    (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [call.high_P])) hl
  refine ⟨?_,hb.2⟩
  have h := Reindex.mixed (DQ.cube_nonempty A.a hp) hm hc hb.1
  simpa only [g,placed,placeShift,add_assoc,opened] using h
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
