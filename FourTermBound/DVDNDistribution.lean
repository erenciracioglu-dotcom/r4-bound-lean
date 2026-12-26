module

public import FourTermBound.DVDNDeckRead
public import FourTermBound.DVDNCoeffMean
public import FourTermBound.DVFiniteTilt
public import FourTermBound.DVDNTiltCost
public import FourTermBound.DVDNCenterHit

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

/-- Data from the chart at one center. The mass condition concerns
translations of the real density only. No sample probabilities occur
in this structure. Coordinates in X use twice the symmetric form. -/
structure LiftLaw (A : Chart p w U) where
  density : A.Coeff → ℝ
  regular : DM.Profile density 2 (P p^6)
  total : DM.ShiftMean density 1
  chart : ∀ X, 0 < density X → A.charted X
  localize : ∀ X, 0 < density X → ∀ z ∈ A.box.sites,
    bounds (fun j => DM.readAt X.val (A.homogeneous z) j / 2) A.b (chartWidth (B p) w)
  retain : ∀ X, 0 < density X → Products p A.a (DS.rest p A.a)

namespace LiftLaw
variable (H : LiftLaw A) (call : Call p C δ w t I f U)

def sampleWeight (u : Inputs A) := H.density (A.coefficients call u)

include call in
lemma free_cover : (↑(2:ℕ):ℝ) ≤ exp (P p^6) := by
  norm_num only [Nat.cast_ofNat]
  linarith only [Chart.cost_6 call,call.high_P,add_one_le_exp (P p^6)]

def normalizer := (A.prior call).apply (H.sampleWeight call)

lemma normalization : |H.normalizer call - 1| ≤ tol p :=
  A.prior_coefficient call (by decide) (free_cover call) H.regular H.total

lemma normalizer_lb : 1/2 ≤ H.normalizer call := safe_mass call (H.normalization call)

lemma normalizer_pos : 0 < H.normalizer call := by linarith only [H.normalizer_lb call]

def decode : Rule.Decode (A.prior call) (H.sampleWeight call) (fun L : Drawn A => L.R.inputs) where
  get u := {
    R := ⟨u.val.1,u.val.2,((A.supported call _).mp u.property.1).1,
      ((A.supported call _).mp u.property.1).2⟩
    P := A.deckPoly (A.coefficients call u.val)
    D := H.retain _ u.property.2
  }
  back _ := rfl

lemma positive (u) (_ : u ∈ (A.prior call).nodes) : 0 ≤ H.sampleWeight call u :=
  (H.regular.cap _).1

def law : Rule (Drawn A) :=
  (H.decode call).tilted (H.positive call) (H.normalizer_pos call)

lemma law_full : (H.law call).apply (fun _ => 1) = 1 :=
  (H.decode call).full (H.positive call) (H.normalizer_pos call)

lemma spatial (g : Inputs A → ℝ) :
    (H.law call).apply (fun L => g L.R.inputs) =
    (A.prior call).apply (fun u => g u * H.density (A.coefficients call u)) / H.normalizer call :=
  (H.decode call).project (H.positive call) (H.normalizer_pos call) g

theorem located : Located (H.law call) := by
  intro L hL z hz
  have he := (H.decode call).corresponds hL
  have ht := H.localize (A.coefficients call L.R.inputs) he.2 z hz
  simp only [A.observed,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact ht

theorem dominated : Dominated call (H.law call) := by
  intro R
  let g : Inputs A → ℝ := fun u => if R u then 1 else 0
  change (H.law call).apply (fun L => g L.R.inputs) ≤ exp (P p^7)*(A.prior call).apply g
  rw [H.spatial call,div_le_iff₀ (H.normalizer_pos call)]
  have hu : exp (P p^6) ≤ exp (P p^7) * H.normalizer call := by
    linarith only [tilt_cost call,
      mul_le_mul_of_nonneg_left (H.normalizer_lb call) (exp_pos (P p^7)).le]
  rw [mul_right_comm,← Rule.mul]
  apply Rule.mono
  intro u _
  have hg : 0 ≤ g u := by unfold g; split <;> norm_num
  rw [mul_comm (g u)]
  exact mul_le_mul_of_nonneg_right ((H.regular.cap _).2.trans hu) hg

end LiftLaw
end DN
end FourTerm
