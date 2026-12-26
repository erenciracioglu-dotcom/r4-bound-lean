module

public import FourTermBound.DVJoint
public import FourTermBound.DVFixSmall

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B E K P T

/-- The consequences needed of DT (1), DT (2), and the chart parameters of DL.
The two lists are the small and big actual axes in DN, each in its own indexing.
Only the specialization of the test for each fixed small input is required. -/
def DTScore (p : ℕ) (w g : ℝ) (I : Box) (f : Pt I.n → ℝ) {d : ℕ}
    (U : Fiber I d) (d₀ k₀ u : ℕ) : Prop :=
  ∃ (b : Vec d) (μ : ℝ) (a n h s : ℕ)
    (R : Blocks n a (pairs p)) (V : Progressions n) (N : Vec a)
    (L : Blocks s h (pairs p)) (J : Progressions s) (M : Vec h)
    (F : Test d₀ k₀) (G : Pt s → Joint I.n n d₀ k₀)
    (H : Fin a → Pt d) (e : Fin a → Vec d → ℝ)
    (A : Fin h → Pt d) (e' : Fin h → Vec d → ℝ)
    (W : Vec I.n → Vec d → ℝ) (D : Fin k₀ → Vec d)
    (m : ℕ) (r : Pt I.n) (t : Pt d),
    a+h ≤ d ∧ n+s = u ∧
    Actual (B p) (T p) R V N ∧ (∀ i, exp (B p^100000) < N i^2) ∧
    Actual (B p) (T p) L J M ∧ (∀ i, M i^2 ≤ exp (B p^100000)) ∧
    Data F (B p) ∧ 0 < m ∧ log m ≤ B p ^ 250 ∧ MaskBounds W (dtLip (B p)) ∧
    Coordinates I (chartPolys U (idCut I) b) H (DJ.squares N) e (chartWidth (B p) w) ∧
    (∀ i, Local.Lip (e i) (dtLip (B p))) ∧
    Coordinates I (chartPolys U (idCut I) b) A (DJ.squares M) e' (chartWidth (B p) w) ∧
    (∀ i, Local.Lip (e' i) (dtLip (B p))) ∧
    exp (-P p/2) ≤ μ ∧
    avg I.sites (fun i => indicator
      (Local.block (value (chartPolys U (idCut I) b) i) (chartWidth (B p) w))) ≤ μ*exp (B p^5) ∧
    μ * exp (-(B p^250)) ≤ avg I.sites (fun i =>
      dtTerm W D H (DJ.squares N) R V A (DJ.squares M) L J F G m r t
        (chartWidth (B p) w) (value (chartPolys U (idCut I) b) i) i (normalized I i) (f i-g))

def ToDT (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ d₀ k₀ u : ℕ, GroupSize C t d₀ k₀ ∧ u ≤ d*(2*pairs p+1) ∧
      DTScore p w ((1+c)*t) I f U d₀ k₀ u

variable {C p d d₀ k₀ u : ℕ} {w t c δ g : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}

theorem DTScore.reduce (h : DTScore p w g I f U d₀ k₀ u)
    (call : Call p C δ w t I f U) (hu : u ≤ d*(2*pairs p+1)) :
    JointScore p w g I f U d₀ k₀ u := by
  obtain ⟨b,μ,a,n,h,s,R,V,N,L,J,M,F,G,H,e,A,e',W,D,m,r,t',ha,hn,
    hR,hN,hL,hM,hF,hm,hl,hW,hH,he,hA,he',hμ,hC,hscore⟩ := h
  have hx := call.forecast.large
  have hn' : n ≤ u := by omega
  have ha' : (a:ℝ) ≤ B p := (Nat.cast_le.mpr (by omega : a ≤ d)).trans call.capacity
  have hh : (h:ℝ) ≤ B p := (Nat.cast_le.mpr (by omega : h ≤ d)).trans call.capacity
  have hc := (Nat.cast_le.mpr hn').trans (call.u_bound hu)
  obtain ⟨z,W',_,hw',ht⟩ := fix_small hx (call.power_P (by decide)) hμ hh hW
    (fun i => pow_pos (hL.pos i) 2) hM (hL.load hx hh) hA he' hC hscore
  refine ⟨b,a,n,R,V,N,F,G z,H,e,W',D,m,r,t',by omega,hn',hR.big hx hc hN,hF,hm,hl,hw',hH,
    fun i => (he i).increase (dt_lip_le hx),?_,?_,ht⟩
  · exact fun z hz i => (hR.variable_bound hx z hz i).trans call.raw_T
  · intro z
    apply (hR.load hx ha' z).trans
    apply exp_monotone
    exact (call.power_P (by decide)).trans (le_self_pow₀ (by linarith only [call.high_P]) (by decide))

theorem dt_to_joint (forward : ToDT C c δ) : ToJoint C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,u,hs,hu,h⟩ := forward _ _ _ _ _ _ _ call
  exact ⟨d₀,k₀,u,hs,hu,h.reduce call hu⟩

/-- The interval bound from general DK, the DJ comparison, and the forward
analysis through DT. This includes the score argument of DU in Lean. -/
theorem dt_conditional (hc : 0 < c) (hc' : c ≤ 1/4) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dk : Preparation C) (dj : DJ.Comparison C) (forward : ToDT C c δ) : Claim :=
  spatial_conditional hc hc' hδ hδ' dk dj (dt_to_joint forward)

end FourTerm
