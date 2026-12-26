module

public import FourTermBound.DVDJInput
public import FourTermBound.DVBelow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B E K P

/-- The intermediate assertion through DU (4), after separating off the small
integer axes and taking the two spatial cuts. Only the big axes are retained.
The chart comes from the original d polynomials. -/
def Separated (p : ℕ) (w g : ℝ) (I : Box) (f : Pt I.n → ℝ) {d : ℕ} (U : Fiber I d)
    (d₀ k₀ u : ℕ) : Prop :=
  ∃ (T : Box) (j : Cut T I) (center : Vec d) (y₀ : Vec I.n)
    (a n : ℕ) (R : Blocks n a (pairs p)) (V : Progressions n) (N : Vec a)
    (F : Test d₀ k₀) (G : Orbit n d₀ k₀) (H : Fin a → Pt d) (e : Fin a → Vec d → ℝ)
    (Z : Fin k₀ → Quad T.n) (W : Vec I.n → Vec d → ℝ) (D : Fin k₀ → Vec d)
    (m : ℕ) (t : Pt d),
    0 < T.n ∧ T.n ≤ I.n + d₀ + k₀*u ∧ I.volume - P p ^ 30 ≤ T.volume ∧
    (∀ z ∈ T.sites, ∀ i, |normalized I (j.atPt z) i - y₀ i| ≤ localRadius (B p)) ∧
    a ≤ d ∧ n ≤ u ∧ DJ.Big (B p) R V N ∧ Data F (B p) ∧
    0 < m ∧ log m ≤ B p ^ 250 ∧ MaskBounds W (earlyLip (B p)) ∧
    Coordinates T (chartPolys U j center) H (DJ.squares N) e (chartWidth (B p) w) ∧
    (∀ i, Local.Lip (e i) (earlyLip (B p))) ∧
    SeparatedScore T (f ∘ j.atPt) g (chartPolys U j center) Z (normalized I ∘ j.atPt)
      W D H (DJ.squares N) (R.sample V F G) m t (B p) (chartWidth (B p) w)

def ToSeparated (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ d₀ k₀ u : ℕ, GroupSize C t d₀ k₀ ∧ u ≤ d*(2*pairs p+1) ∧
      Separated p w ((1+c)*t) I f U d₀ k₀ u

variable {C : ℕ} {c δ : ℝ}

theorem separated_to_chart (hc : 0 < c) (dj : DJ.Comparison C) (forward : ToSeparated C c δ) :
    ToChart C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,u,hg,hu,T,j,b,y₀,a,n,R,V,N,F,G,H,e,Z,W,D,m,r,
      hd,hn,hcost,hclose,ha,hn',hbig,hF,hm,hm',hW,he,hl,hs⟩ :=
    forward _ _ _ _ _ _ _ call
  have hx := call.forecast.large
  have hj := DJ.inputs call hg hu ha hn' hbig hF
  obtain ⟨q,A,hq,hq',hadj⟩ := dj.use (pow_pos call.parameter_pos 160) hj G
  have hf := (j.sparse call.sparse).bounds
  have hN : ∀ i, 0 < DJ.squares N i := fun i => pow_pos (hbig.pos i) 2
  have hφ : ∀ z ∈ (R.sample V F G).sites, TestBounds ((R.sample V F G).φ z) (earlyLip (B p)) :=
    fun z _ => from_test hx hF G z
  have ht : 0 < (1+c)*t := mul_pos (by positivity) call.target
  have ht' := hs.below (fun z h => (hf z h).2) hN hW (fun z h _ => ((hφ z h).cap _).1)
  obtain ⟨W',l,r',h₁,h₂,h₃,h₄⟩ := Smoothing.extract hs hx
    ((Nat.cast_le.mpr ha).trans call.capacity) hf ⟨ht.le,ht'.le⟩
    hN hW hm hm' he hl hφ hq hq' hadj
  exact ⟨d₀,k₀,u,hg,hu,T,j,b,y₀,Z,W',l,r',hd,hn,hcost,h₁,h₂,h₃,hclose,h₄⟩

/-- Conditional on DK, the forward analysis up to (4) of DU, and the statement of DJ. -/
theorem separated_conditional (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dk : Preparation C) (dj : DJ.Comparison C) (forward : ToSeparated C c δ) : Claim :=
  chart_conditional hc hc' hδ hδ' dk (separated_to_chart hc dj forward)

end FourTerm
