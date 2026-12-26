module

public import FourTermBound.DVCodeImage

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

def event (X : Table n j) (words : σ → Mono n → χ → ℤ) (h : Face j → Pt d) (s : σ) :=
  sendZ (quadratics X) (words s) =
    fun r => readZ (Series.sign r) (fun t => K.digit (h t))

def deckTarget (h : Face j → Pt d) (p : Pos j × γ) :=
  readZ (Series.sign p.1) (fun t => K.label (h t)) p.2

def values (X : Table n j) (v : Mono n → Vec d) (t : Face j) := readR (whenAt X t) v

def wanted (S : RealAxes W γ) (X : Table n j) (v : Mono n → Vec d)
    (h : Face j → Pt d) (p : Pos j × γ) :=
  readR (Series.sign p.1) (fun t => S.coords (values X v t - lift (h t))) p.2

lemma target_identity (v : Mono n → Vec d) (he : K.event X words h s) :
    imagePoint (quadratics X) M (insideAt S v) (K.offset words) s (K.deckTarget h) =
      wanted S X v h := by
  have hread (k : Pos j) : readR (Series.sign k) (values X v) =
      sendR (quadratics X) v k := by
    unfold values
    simp_rw [← sentR]
    exact backR _ _
  funext p
  obtain ⟨k,i⟩ := p
  have ht := K.read_base (Series.sign k) (values X v)
    (fun t => K.digit (h t)) (fun t => K.label (h t))
  simp only [K.base_identity,hread] at ht
  refine (congrFun (K.image_eq (quadratics X) v words s (K.deckTarget h) k) i).trans ?_
  rw [show sendZ (quadratics X) (words s) k =
    readZ (Series.sign k) (fun t => K.digit (h t)) from congrFun he k]
  exact congrFun ht.symm i

def Fits (W : Kernel d) (X : Table n j) (v : Mono n → Vec d) (h : Face j → Pt d) :=
  ∀ t, W.mem (values X v t) ∧ (∀ k, h t k = nearest (values X v t k))

def Tight (X : Table n j) (v : Mono n → Vec d) (h : Face j → Pt d) (a : ℝ) :=
  ∀ t k, |values X v t k - h t k| ≤ a

end Code
end DL
end FourTerm
