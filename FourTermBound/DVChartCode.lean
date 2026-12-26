module

public import FourTermBound.DVAxesPolar
public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


variable {χ : Type} [Fintype γ] {S : RealAxes W γ} {M : Matrix γ γ ℝ}

def readRow (r : Pt d) (h : Pt d) := ∑ k, r k * h k

/-- A chart in integral coordinates. The deck word we add in the
periodization has the negative sign of the deck coordinates of the
nearest integer. The rows for the perpendicular component already
include the sign from DL §2. -/
structure Code (S : RealAxes W γ) (M : Matrix γ γ ℝ) (χ : Type) where
  deck : γ → Pt d
  sheet : χ → Pt d
  drift : (χ → ℝ) →ₗ[ℝ] (γ → ℝ)
  extra : (χ → ℝ) →ₗ[ℝ] Vec d
  onto : ∀ (z : χ → ℤ) (b : γ → ℤ), ∃ h : Pt d,
    (∀ a, readRow (sheet a) h = z a) ∧ (∀ i, -readRow (deck i) h = b i)
  along : ∀ h : Pt d, S.coords (lift h) =
    M.mulVec (lift (fun i => readRow (deck i) h)) -
      drift (lift (fun a => readRow (sheet a) h))
  across : ∀ h : Pt d, S.embed (S.coords (lift h)) - lift h =
    extra (lift (fun a => readRow (sheet a) h))

namespace Code
variable (K : Code S M χ)

def label (h : Pt d) (i : γ) := -readRow (K.deck i) h
def digit (h : Pt d) (a : χ) := readRow (K.sheet a) h

def base (v : Vec d) (z : χ → ℤ) (b : γ → ℤ) :=
  M.mulVec (lift b) + (S.coords v + K.drift (lift z))

def displacement (q : γ → ℝ) (z : χ → ℤ) := S.embed q + K.extra (lift z)

lemma base_identity (v : Vec d) (h : Pt d) :
    K.base v (K.digit h) (K.label h) = S.coords (v-lift h) := by
  have he : lift (K.label h) = -lift (fun i => readRow (K.deck i) h) := by
    funext i; simp [label,lift]
  rw [base,he,mulVec_neg,map_sub,K.along]
  unfold digit
  abel

lemma residual_identity {v : Vec d} (hv : W.mem v) (h : Pt d) :
    K.displacement (S.coords (v-lift h)) (K.digit h) = v-lift h := by
  rw [displacement,map_sub,map_sub,S.right _ hv]
  unfold digit
  rw [← K.across]
  abel

lemma identify {v : Vec d} (hv : W.mem v) {z : χ → ℤ} {b : γ → ℤ} {u : γ → ℝ} {a : ℝ}
    (ha : a < 1/2) (he : K.base v z b = u)
    (hs : ∀ k, |K.displacement u z k| ≤ a) :
    let h : Pt d := fun k => nearest (v k)
    z = K.digit h ∧ b = K.label h ∧ ∀ k, |v k - h k| ≤ a := by
  obtain ⟨h,hz,hb⟩ := K.onto z b
  have ez : z = K.digit h := (funext hz).symm
  have eb : b = K.label h := (funext hb).symm
  rw [ez,eb,K.base_identity] at he
  rw [ez,← he,K.residual_identity hv] at hs
  have hh : (fun k => nearest (v k)) = h := funext fun k =>
    nearest_eq ((hs k).trans_lt ha)
  simp only [hh]
  refine ⟨ez,eb,fun k => ?_⟩
  rw [show nearest (v k) = h k from congrFun hh k]
  exact hs k

end Code
end DL
end FourTerm
