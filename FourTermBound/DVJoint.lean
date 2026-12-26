module

public import FourTermBound.DVCutAll

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B E K P

/-- DU (3) on the original spatial box, with the small axes already fixed.
Only the weaker margin exp(-P) and caps exp(P²) are needed. -/
def JointScore (p : ℕ) (w g : ℝ) (I : Box) (f : Pt I.n → ℝ) {d : ℕ}
    (U : Fiber I d) (d₀ k₀ u : ℕ) : Prop :=
  ∃ (center : Vec d) (a n : ℕ) (R : Blocks n a (pairs p)) (V : Progressions n)
    (N : Vec a) (F : Test d₀ k₀) (G : Joint I.n n d₀ k₀)
    (H : Fin a → Pt d) (e : Fin a → Vec d → ℝ) (W : Vec I.n → Vec d → ℝ)
    (D : Fin k₀ → Vec d) (m : ℕ) (r : Pt I.n) (t : Pt d),
    a ≤ d ∧ n ≤ u ∧ DJ.Big (B p) R V N ∧ Data F (B p) ∧
    0 < m ∧ log m ≤ B p ^ 250 ∧ MaskBounds W (earlyLip (B p)) ∧
    Coordinates I (chartPolys U (idCut I) center) H (DJ.squares N) e (chartWidth (B p) w) ∧
    (∀ i, Local.Lip (e i) (earlyLip (B p))) ∧
    (∀ z ∈ V.support, Bounded (asReal z) (rawCap (P p))) ∧
    (∀ z, R.loads V (DJ.squares N) z ≤ rawCap (P p)) ∧
    exp (-P p) < avg I.sites (fun y =>
      jointTerm W D H (DJ.squares N) R V F G m r t (B p) (chartWidth (B p) w)
        (value (chartPolys U (idCut I) center) y) y (normalized I y) (f y-g))

def ToJoint (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ d₀ k₀ u : ℕ, GroupSize C t d₀ k₀ ∧ u ≤ d*(2*pairs p+1) ∧
      JointScore p w ((1+c)*t) I f U d₀ k₀ u

variable {C p d d₀ k₀ u : ℕ} {w t c δ g : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}

theorem JointScore.separate (h : JointScore p w g I f U d₀ k₀ u)
    (call : Call p C δ w t I f U) (hu : u ≤ d*(2*pairs p+1)) (hg : 0 ≤ g) :
    Separated p w g I f U d₀ k₀ u := by
  obtain ⟨b,a,n,R,V,N,F,G,H,e,W,D,m,r,t',ha,hn,hbig,hF,hm,hl,hw,hco,he,hv,hmass,ht⟩ := h
  have hs : ∀ i, 0 < DJ.squares N i := fun i => pow_pos (hbig.pos i) 2
  let score (y : Pt I.n) := jointTerm W D H (DJ.squares N) R V F G m r t'
    (B p) (chartWidth (B p) w) (value (chartPolys U (idCut I) b) y) y (normalized I y) (f y-g)
  have hc : 0 ≤ rawCap (P p) := (exp_pos _).le
  have hf := call.sparse.bounds
  have hg' : g ≤ 1 := by
    obtain ⟨i,hi,hi'⟩ := avg.select ((exp_pos _).trans ht) I.present
    exact (sub_pos.mp (joint_below hs hw hi')).le.trans (hf _ hi).2
  obtain ⟨J,j,y₀,A,Z,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := call.cut_all hu hn hF G r hm hl score
    (fun y hy => joint_cap hs hw hc hmass ((sub_le_self _ hg).trans (hf y hy).2))
    (fun _ _ => joint_skip) ht
  refine ⟨J,j,b,y₀,a,n,R,V,N,F,A,H,e,Z,W,D,m,t',h₁,h₂,h₃,h₄,ha,hn,hbig,hF,
    hm,hl,hw,Coordinates.cut hco j,he,?_⟩
  rw [Box.better] at h₆
  apply lt_of_lt_of_le h₆
  apply sum_le_sum
  intro x hx
  have hv' := hf (j.atPt x) (j.into x hx)
  have hb : |f (j.atPt x)-g| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hg,hg',hv'.1,hv'.2]
  rw [chart_value]
  exact joint_transfer hs hw hmass hb cutError_nonneg hc (h₅ x)
    (fun z hz => h₇ x hx z (hv z hz))

theorem joint_to_separated (hc : 0 < c) (forward : ToJoint C c δ) : ToSeparated C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,u,hs,hu,h⟩ := forward _ _ _ _ _ _ _ call
  exact ⟨d₀,k₀,u,hs,hu,h.separate call hu (mul_pos (by positivity) call.target).le⟩

theorem spatial_conditional (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dk : Preparation C) (dj : DJ.Comparison C) (forward : ToJoint C c δ) : Claim :=
  separated_conditional hc hc' hδ hδ' dk dj (joint_to_separated hc forward)

end FourTerm
