module

public import FourTermBound.DVCodeTarget
public import FourTermBound.DVDeckCollapse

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

namespace Code
variable (K : Code S M χ) {α ι σ : Type} [Fintype α] [Fintype ι]

open FiberSum.Split FiberSum.Split.Whole
open scoped ENNReal
variable [DecidableEq γ]

variable {X : Table n j} {v : Mono n → Vec d} {words : σ → Mono n → χ → ℤ}
  {h : Face j → Pt d} {a : ℝ} {b : Pos j × γ → ℤ} {s : σ}
  {wt : σ → ℝ≥0∞} {f : γ → (Mono n → ℝ) → ℝ} {g : γ → (Pos j → ℝ) → ℝ}

def Safe (X : Table n j) (words : σ → Mono n → χ → ℤ) (wt : σ → ℝ≥0∞)
    (f : γ → (Mono n → ℝ) → ℝ) (a : ℝ) :=
  ∀ s, wt s ≠ 0 → ∀ x : Mono n → γ → ℝ, (∀ i, f i (fun m => x m i) ≠ 0) →
    ∀ t k, |K.displacement (readR (whenAt X t) x) (readZ (whenAt X t) (words s)) k| ≤ a

lemma unique_label (hv : Fits W X v h) (ha : a < 1/2)
    (hs : K.Safe X words wt f a) (hw : wt s ≠ 0)
    {x : Mono n → γ → ℝ} (hx : ∀ i, f i (fun m => x m i) ≠ 0)
    (he : ∀ i, (real (quadratics X)).mulVec (fun m => x m i) =
        Block.take (imagePoint (quadratics X) M (insideAt S v) (K.offset words) s b) i) :
    K.event X words h s ∧ b = K.deckTarget h ∧ Tight X v h a := by
  have hh (t) : readZ (weights t) (sendZ (quadratics X) (words s)) = K.digit (h t) ∧
      readZ (weights t) (Function.curry b) = K.label (h t) ∧
      ∀ k, |values X v t k - h t k| ≤ a := by
    rw [sentZ]
    have hi := K.identify (hv t).1 ha (K.from_solution X v words s b (x:=x) he t)
      (hs s hw x hx t)
    rw [show h t = (fun k => nearest (values X v t k)) from funext (hv t).2]
    exact hi
  refine ⟨?_,?_,fun t => (hh t).2.2⟩
  · unfold event
    funext r
    simp_rw [← fun t => (hh t).1]
    exact (backZ _ _).symm
  funext p
  unfold deckTarget
  simp_rw [← fun t => (hh t).2.1,backZ]
  rfl

theorem matched (hv : Fits W X v h) (ha : a < 1/2) (hs : K.Safe X words wt f a)
    (hg : ∀ i, ∃ e, (left e (quadratics X)).det ≠ 0 ∧ picked e (quadratics X) (f i) = g i)
    {c : ℝ} (hc : Tight X v h a → c = 1) :
    Matches (quadratics X) M g (insideAt S v) (K.offset words) wt
      (K.event X words h) (K.deckTarget h) (wanted S X v h) c := by
  constructor
  · intro s hw b hb
    obtain ⟨x,he,hx⟩ := atom_preimage hg hb
    obtain ⟨ho,hh,ht⟩ := K.unique_label hv ha hs hw (x:=Function.curry x) hx he
    exact ⟨ho,hh,hc ht⟩
  intro s _ he
  exact K.target_identity v he

end Code
end DL
end FourTerm
