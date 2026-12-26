module

public import FourTermBound.DVOnSameSlice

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

lemma baseline_range (hc : 0 < c) (hc' : c ≤ 1/16) (ha : exp (-(b/4)) ≤ c*α)
    (ha' : α ≤ 1) (hb : 100 ≤ b) :
    exp (-scalarCost b) ≤ baseline c α ∧ baseline c α ≤ 2 := by
  have hp : 0 < α := pos_of_mul_pos_right ((exp_pos _).trans_le ha) hc.le
  constructor
  · apply (exp_monotone (show -scalarCost b ≤ -(b/4) by linarith only [hb,cost_grows hb])).trans
    exact ha.trans (mul_le_mul_of_nonneg_right (by linarith only [hc] : c ≤ 1+2*c) hp.le)
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ 1+2*c) ha').trans (by linarith only [hc'])

lemma Ranges.conclude (h : Ranges I J N U b)
    (hD : (D:ℝ) ≤ b) (df : Scalar D c) (hc : 0 < c) (hc' : c ≤ 1/16)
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
  apply df I J N U S _ (hD.trans (cost_grows h.large)) (h.scalar hn hL hS) f A g _
    hf.bounds (hA.increase (cost_grows h.large)) hv.1 hv.2
  intro V hV
  exact le_of_not_ge fun hx => hbad V hV ⟨g,hx⟩

theorem reduced (hab : Absolute D c) (dh : Exchange D) (df : Scalar D c)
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
  exact ⟨A,hA,hu.conclude hD df hc hc' h0 hl hf he hA.2 hS g hg⟩

end DI.Sample
end FourTerm
