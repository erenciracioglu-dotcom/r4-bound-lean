module

public import FourTermBound.DVInverseBudget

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


lemma constant_high (hd : 1000000 ≤ D) : D ≤ constant D :=
  le_self_pow₀ (by omega) (by decide)

lemma large_enough (hd : 1000000 ≤ D) : 100000 ≤ constant D :=
  (show 100000 ≤ D by omega).trans (constant_high hd)

/-- Assembly of DI (1) before the uniform list step. -/
theorem individual (h : Ready D c) (hc : 0 < c) (hc' : c ≤ 1/16)
    (dc : Absolute D c) (dh : Exchange D) (df : Scalar D c) :
    Individual (constant D) c := by
  intro I t hn ht ht'
  dsimp only
  rw [← power_identity]
  intro hI f hf ha
  obtain ⟨hb,hD,hn'⟩ := h.setup I.n t
  obtain ⟨J,N,hs,hw,hl,hi⟩ := h.box hb hD hI
  have hd := h.size
  obtain ⟨A,hA,V,hV,hg⟩ := reduced dc dh df hD (by omega) hc hc' hs hw ht ht' hf ha hb
    (h.price I.n ht ha) (small_cost hd I.n t) hn hn' hl hi
  have he : scaleAt D I.n t ≤ scaleAt D I.n t ^ 5000000 :=
    le_self_pow₀ (by linarith only [hb]) (by decide)
  have hl' := scalar_fee (show 100 ≤ scaleAt D I.n t by linarith only [hb])
  obtain ⟨g,hg⟩ := hg
  exact ⟨A,grow (constant_high hd) he hA,V,DP.enlarge hV hl',
    g,(exp_monotone (neg_le_neg hl')).trans hg⟩

theorem uniform (h : Ready D c) (hc : 0 < c) (hc' : c ≤ 1/16)
    (dc : Absolute D c) (dh : Exchange D) (df : Scalar D c) :
    Uniform (constant D ^ 8) c :=
  (individual h hc hc' dc dh df).uniform (large_enough h.size) hc (by linarith only [hc'])

end DI.Sample
end FourTerm
