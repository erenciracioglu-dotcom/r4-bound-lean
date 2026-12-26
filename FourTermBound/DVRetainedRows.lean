module

public import FourTermBound.DVPureEnvelope
public import FourTermBound.DVLocalSampler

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


def realized (A : Chart p w U) (L : A.Coeff) (i : Fin A.a) (m : Mono A.total) :=
  mat A.row (fun j => errorAt A L m j / chartWidth (B p) w) i

def FitsProducts (A : Chart p w U) (D : Products p A.a (DS.rest p A.a)) (L : A.Coeff) :=
  ∀ i, (allRow (A:=A) D i).Envelope (realized A L i)

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

variable (hu : A.AllUpper) (ha : H.Aligned) (y : Center U)


include call hc

lemma real_fits (hl : J.input L ≠ 0) (i : γ) :
    (allRow (A:=A) J.D (J.loc i)).Envelope (realized A L (J.loc i)) := by
  have ht := H.live call hc hl
  have he : G.words (ticket G L) = G.digitAt L :=
    funext fun m => (H.identifies call hc ht m).1
  have hr : realized A L (J.loc i) =
      fun m => G.argument L (ticket G L) (G.labelAt L) m i := by
    funext m
    rw [G.at_target he,G.coordinate]
    rfl
  rw [hr]
  exact (allRow (A:=A) J.D (J.loc i)).real_envelope A.big (ht.2 i)

include hd ha
omit hc in
lemma discrete_value (L : A.Coeff) (i : β) (m : Mono A.total) :
    realized A L (H.large.loc i) m = (ticket G L i m:ℝ)/H.large.size i := by
  have hv := call.dm_prices.hv
  rw [realized,ha,DN.coordinate,ticket,H.digit_error hd,H.sheets]
  change -(chartWidth (B p) w * rowValue (A.deck (H.large.loc i))
    (fun j => _ / chartWidth (B p) w)) / _ =
      -rowValue (A.deck (H.large.loc i)) (errorAt A L m) / _
  simp only [rowValue,mul_sum,← mul_div_assoc,mul_div_cancel₀ _ hv.ne']

lemma sheet_fits (hl : J.input L ≠ 0) (i : β) :
    (allRow (A:=A) J.D (H.large.loc i)).Envelope (realized A L (H.large.loc i)) := by
  have ht := (H.live call hc hl).1
  rw [H.weights] at ht
  have hz := H.large.nonzero ht i
  have he := all_envelope (A:=A) J.D (H.large.loc i) (H.large.size_pos i) hz.1 hz.2
  rw [show realized A L (H.large.loc i) =
    fun m => (ticket G L i m:ℝ)/H.large.size i from funext (H.discrete_value call hd ha L i)]
  exact he

theorem fits (hl : J.input L ≠ 0) : FitsProducts A J.D L := by
  intro i
  obtain ⟨s,rfl⟩ := H.equiv.surjective i
  cases s with
  | inl j => exact H.real_fits call hc hl j
  | inr j => exact H.sheet_fits call hc hd ha hl j

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
