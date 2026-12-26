module

public import FourTermBound.DVDFComparison
public import FourTermBound.DVInverseAssembly

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable {g : Orbit I.n A.d A.k} {S : Progressions J.n} {w : Pt I.n → ℝ} {u : ℝ}


lemma Ranges.with_tree (h : Ranges I J N U b)
    (hD : (D:ℝ) ≤ b) (df : DF.Comparison D c) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hn : 0 < I.n) (hL : b^5000000 ≤ log N) (hf : Sparse I f)
    (ha : exp (-(b/4)) ≤ c*avg I.sites f) (hA : Data A.F b)
    (hS : Slice (b^200000) J S) (g : Orbit I.n A.d A.k)
    (he : exp (-(b^200000)) ≤ (rule I J.n U).prob
        (fun P => exp (-b)/4 ≤ carried A g S (weight I f c) P)) :
    ∃ V : Progressions I.n, Slice (scalarCost b ^ 15) I V ∧
      A.hit V (fun x => f x - baseline c (avg I.sites f)) (exp (-(scalarCost b ^ 15))) := by
  have he' := h.preserved he
  have hu := avg.bound (f:=f) (s:=I.sites) ⟨_,I.origin⟩ fun x hx => (hf.bounds x hx).2
  have hv := baseline_range hc hc' ha hu h.large
  by_contra! hbad
  apply he'.not_ge
  apply df.event (G:=g) hD hc (by linarith only [hc']) h hL (h.scalar hn hL hS)
    hf.bounds hA hv.1 hv.2
  intro V hV
  exact le_of_not_ge fun hx => hbad V hV ⟨g,hx⟩

theorem tree_reduced (hab : Absolute D c) (dh : Exchange D) (df : DF.Comparison D c)
    (hD : (D:ℝ) ≤ b) (hd : 100 ≤ D) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hs : Sides J N) (hw : ∀ j, D ≤ J.H j)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Sparse I f) (ha : t/2 ≤ avg I.sites f)
    (hb : 1000000 ≤ b) (he : exp (-(b/4)) ≤ c*avg I.sites f)
    (hz : localCost D t ^ 6 ≤ b/4)
    (h0 : 0 < I.n) (hn : (I.n:ℝ) ≤ b)
    (hl : b^5000000 ≤ log N) (hi : I.Long (100*log N)) :
    ∃ A : Item, A.allowed D b t ∧
      ∃ V : Progressions I.n, Slice (scalarCost b ^ 15) I V ∧
        A.hit V (fun x => f x-(1+2*c)*avg I.sites f) (exp (-(scalarCost b ^ 15))) := by
  have hl' := (pow_le_pow_right₀ (show 1 ≤ b by linarith only [hb])
    (by decide : (200000:ℕ) ≤ 5000000)).trans hl
  obtain ⟨U,hu,A,hA,hp⟩ := chosen hab hd hc hc' hs hw ht ht' hf ha hb he hz h0 hn hl' hi
  obtain ⟨g,S,hS,hg⟩ := dh I J N U b h0 hD hu _ A (input hc hc' hf) hA.2 hp
  exact ⟨A,hA,hu.with_tree hD df hc hc' h0 hl hf he hA.2 hS g hg⟩

theorem tree_individual (h : Ready D c) (hc : 0 < c) (hc' : c ≤ 1/16)
    (dc : Absolute D c) (dh : Exchange D) (df : DF.Comparison D c) :
    Individual (constant D) c := by
  intro I t hn ht ht'
  dsimp only
  rw [← power_identity]
  intro hI f hf ha
  obtain ⟨hb,hD,hn'⟩ := h.setup I.n t
  obtain ⟨J,N,hs,hw,hl,hi⟩ := h.box hb hD hI
  have hd := h.size
  obtain ⟨A,hA,V,hV,hg⟩ := tree_reduced dc dh df hD (by omega) hc hc' hs hw ht ht' hf ha hb
    (h.price I.n ht ha) (small_cost hd I.n t) hn hn' hl hi
  have he : scaleAt D I.n t ≤ scaleAt D I.n t ^ 5000000 :=
    le_self_pow₀ (by linarith only [hb]) (by decide)
  have hl' := scalar_fee (show 100 ≤ scaleAt D I.n t by linarith only [hb])
  obtain ⟨g,hg⟩ := hg
  exact ⟨A,grow (constant_high hd) he hA,V,DP.enlarge hV hl',
    g,(exp_monotone (neg_le_neg hl')).trans hg⟩


end DI.Sample
end FourTerm
