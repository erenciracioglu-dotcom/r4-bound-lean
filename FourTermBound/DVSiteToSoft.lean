module

public import FourTermBound.DVSectionSum
public import FourTermBound.DVGridBill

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

def smoothed :=
  avg S.smallPart.support fun u => avg S.large.support fun v =>
    evaluate S R Z (H.full V S R u v)

include call
lemma site_loss (hg : R.Good) (hμ : exp (-(b^6)) ≤ A.μ) :
    |avg I.sites (fun x => S.weight R h x * readerAt A V x) -
      avg I.sites (fun x => Z.value h x * readerAt A V x)| ≤ exp (-(b^(1800*23:ℕ))) := by
  rw [pow_mul,← avg.sub]
  apply (avg.abs_le_avg _ _).trans
  apply le_trans _ (Z.loss h call hg hμ)
  apply avg.mono
  intro x _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (V.cap _ _ _)

include hc hd ha he hm hq hl

include hu hv in
lemma at_labels :
    |layered V S R u v h Z - evaluate S R Z (H.full V S R u v)| ≤
      exp (-(b^41000)) := by
  have hb := A.big.trans S.room
  have h₀ := H.layer_cost call hc hd ha V S R u v h Z he hu hv hm hq hl
  have h₁ := H.restore_load V S R u v Z hm
  rw [← pow_mul] at h₁
  have hz : exp (-P p) ≤ exp (-(b^60000)) :=
    exp_monotone (neg_le_neg (he.trans (base_time call)))
  have h₂ := h₀.trans ((mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans
    (DP.pay hb (by decide) (by decide : 42000 < 60000)))
  have h₃ := h₁.trans ((mul_le_mul_of_nonneg_right (S.safe R call).jac (exp_pos _).le).trans
    (DP.pay hb (by decide) (by decide : 42000 < 1800*24)))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₃).trans
    (DP.sum_errors hb (by decide) (by decide)))

theorem to_soft (hg : R.Good) (hμ : exp (-(b^6)) ≤ A.μ) :
    |avg I.sites (fun x => S.weight R h x * readerAt A V x) - H.smoothed V S R Z| ≤
      exp (-(b^40500)) := by
  have ht : |avg I.sites (fun x => Z.value h x * readerAt A V x) - H.smoothed V S R Z| ≤
      exp (-(b^41000)) := by
    rw [← total_layers,smoothed,← avg.sub]
    apply avg.abs_le S.smallPart.present
    intro u hu
    rw [← avg.sub]
    apply avg.abs_le S.large.present
    intro v hv
    exact H.at_labels call hc hd ha V S R u v h Z he hu hv hm hq hl
  exact (abs_sub_le _ _ _).trans ((add_le_add (site_loss call V S R h Z hg hμ) ht).trans
    (DP.sum_errors (A.big.trans S.room) (by decide) (by decide)))
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
