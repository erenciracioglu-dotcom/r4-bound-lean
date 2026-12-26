module

public import FourTermBound.DVScanMean
public import FourTermBound.DVBandSupport
public import FourTermBound.DVChartTransport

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

include S in
lemma sheet_cost (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support)
    (i : Axis A) : |(actualSheet A u v i:ℝ)| ≤ scale A i * axisCost p := by
  obtain ⟨z,hz⟩ := S.indices.present
  have hw := actual_cost (site_allowed (S.site_of_labels hz hu hv)) i
  have he : (∑ m, atMono (A.homogeneous (paramSite A z u v)) m * actualInput A i m) =
      actualSheet A u v i := by
    have h₁ : paramSite A z u v ∘ firstAt A = v := by
      funext j
      exact (Fin.append_right z (Fin.append v u) (Fin.castAdd A.small.n j)).trans
        (Fin.append_left v u j)
    have h₂ : paramSite A z u v ∘ lastAt A = u := by
      funext j
      exact (Fin.append_right z (Fin.append v u) (Fin.natAdd A.large.n j)).trans
        (Fin.append_right v u j)
    rcases i with i|i
    · change _ = A.large.R.products v i
      simp only [actualInput,Sum.elim_inl]
      rw [specified_sum]
      conv_rhs => rw [← h₁,Blocks.products,A.large.origin]
      simp [at_mon,Chart.homogeneous]
      rfl
    change _ = A.small.R.products u i
    simp only [actualInput,Sum.elim_inr]
    rw [specified_sum]
    conv_rhs => rw [← h₂,Blocks.products,A.small.origin]
    simp [at_mon,Chart.homogeneous]
    rfl
  rwa [he] at hw

lemma cost_one (h : 100 ≤ B p) : axisCost p ≤ 1 := by
  have hl := cost_small (d:=1) h (by push_cast; linarith only [h])
  norm_num at hl
  linarith only [hl]

include call hc in
theorem section_narrow {W : Pt A.a → Vec A.a → ℝ}
    (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support)
    (hw : ∀ m y, W m y ≠ 0 → ∀ i, |y i| ≤ axisCost p) :
    H.Narrow (actualSheet A u v) W := by
  intro m x e hn k
  have h₀ := hw m _ hn
  have hx (i) : |x i| ≤ axisCost p := by
    simpa only [Reindex.join_left] using h₀ (H.ordering (.inl i))
  have hy (i : Sheets A β) :
      |lift (pieces A (actualSheet A u v) e) i| ≤ H.sheetScale i * axisCost p := by
    rcases i with i|i|i
    · have he := h₀ (H.ordering (.inr i))
      rw [Reindex.join_right,FiberSum.scaled,abs_div,abs_of_pos (H.large.size_pos i),
        div_le_iff₀ (H.large.size_pos i),mul_comm] at he
      exact he
    · simp [pieces,lift,sheetScale]
    exact sheet_cost S u v hu hv i
  have hr := columns_bound (w:=chartWidth (B p) w) J.axes.embed (fun _ => 1) x (cost_nn p)
    (by simpa only [one_mul] using hx) (by simpa only [one_mul] using hc.along) k
  have hz := columns_bound G.code.extra H.sheetScale _ (cost_nn p) hy hc.extra k
  rw [displacement,Pi.add_apply]
  apply (abs_add_le _ _).trans
  apply (add_le_add hr hz).trans
  rw [← add_mul,← add_mul,← Nat.cast_add,H.dimensions,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (cost_small A.big call.capacity) call.dm_prices.hv.le).trans_eq
    (by ring)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
