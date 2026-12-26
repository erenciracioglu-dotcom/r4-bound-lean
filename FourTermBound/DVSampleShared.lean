module

public import FourTermBound.DVDiscountedTest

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


lemma shared_test (hab : Absolute D c) (hd : 100 ≤ D) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hs : Sides J N) (hw : ∀ j, D ≤ J.H j)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Sparse I f) (ha : t/2 ≤ avg I.sites f)
    (hg : good I J f c P) (hz : localCost D t ^ 5 ≤ b) :
    ∃ A ∈ fixed (cost_large hd t) D b t, observed J (weight I f c) b A P := by
  obtain ⟨G,hG,hsc⟩ := hg.test hab hd hc hc' hs hw ht ht' hf ha
  obtain ⟨A,hA,g,he⟩ := common (cost_large hd t) (le_refl D) hz hG ⟨_,J.origin⟩
    (a:=weight I f c ∘ site P) (fun y _ => (weight_cap hc hc' hf _).trans (by norm_num)) hsc
  exact ⟨A,hA,g,(exp_monotone (neg_le_neg hz)).trans he⟩

theorem one_test (hab : Absolute D c) (hd : 100 ≤ D) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hs : Sides J N) (hw : ∀ j, D ≤ J.H j)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Sparse I f) (ha : t/2 ≤ avg I.sites f)
    (hb : 1000000 ≤ b) (he : exp (-(b/4)) ≤ c*avg I.sites f)
    (hz : localCost D t ^ 6 ≤ b/4)
    (hp : c * avg I.sites f / 2 ≤ (rule I J.n U).prob (good I J f c)) :
    ∃ A : Item, A.allowed D b t ∧
      exp (-b) ≤ (rule I J.n U).prob (observed J (weight I f c) b A) := by
  have hl := cost_large hd t
  have hm : localCost D t ^ 5 ≤ b := by
    have hh := pow_le_pow_right₀ (by linarith only [hl] : 1 ≤ localCost D t)
      (by decide : (5:ℕ) ≤ 6)
    linarith only [hh,hz,hb]
  have hv := (mul_le_mul_of_nonneg_right (fixed_card hl D b t) (exp_pos (-b)).le).trans_lt
    ((common_mass hb he hz).trans_le hp)
  obtain ⟨A,hA,hu⟩ := Rule.pigeonhole (observed J (weight I f c) b)
    (fun _ _ hg => shared_test hab hd hc hc' hs hw ht ht' hf ha hg hm) hv
  exact ⟨A,fixed_ok hl hA,hu.le⟩

theorem chosen (hab : Absolute D c) (hd : 100 ≤ D) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hs : Sides J N) (hw : ∀ j, D ≤ J.H j)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Sparse I f) (ha : t/2 ≤ avg I.sites f)
    (hb : 1000000 ≤ b) (he : exp (-(b/4)) ≤ c*avg I.sites f)
    (hz : localCost D t ^ 6 ≤ b/4)
    (h0 : 0 < I.n) (hn : (I.n:ℝ) ≤ b)
    (hl : b^200000 ≤ log N) (hi : I.Long (100*log N)) :
    ∃ U, Ranges I J N U b ∧ ∃ A : Item, A.allowed D b t ∧
      exp (-b) ≤ (rule I J.n U).prob (observed J (weight I f c) b A) := by
  obtain ⟨U,hu,hp⟩ := draw hs hb h0 hn hl hi hc (by linarith only [hc']) hf he
  exact ⟨U,hu,one_test hab hd hc hc' hs hw ht ht' hf ha hb he hz hp⟩

end DI.Sample
end FourTerm
