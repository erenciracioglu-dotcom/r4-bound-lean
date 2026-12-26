module

public import FourTermBound.DVDIChoices

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

variable {c : ℝ}

/-- The common group and nonnegative invariant test. -/
structure Item where
  d : ℕ
  k : ℕ
  F : Test d k

def Item.allowed (A : Item) (C : ℕ) (b t : ℝ) : Prop :=
  GroupSize C t A.d A.k ∧ Data A.F b

def Item.score {n : ℕ} (A : Item) (V : Progressions n)
    (f : Pt n → ℝ) (g : Orbit n A.d A.k) :=
  avg V.support fun z => f z * g.test A.F z

def Item.hit {n : ℕ} (A : Item) (V : Progressions n)
    (f : Pt n → ℝ) (u : ℝ) : Prop := ∃ g, u ≤ A.score V f g

def size (C n : ℕ) (t : ℝ) :=
  (C:ℝ)*(2+n+complexity t)^(10^11:ℕ)

/-- DI (1) with its common list refinement at L' = complexity t.
Only the effective corollary at a supplied upper budget b is needed.
Slice, orbit and menu index may depend on the particular sparse function. -/
def Uniform (C : ℕ) (c : ℝ) : Prop :=
  ∀ (I : Box) (b t : ℝ), 0 < I.n → 100 ≤ b → 0 < t → t ≤ 1 →
    size C I.n t ≤ b → I.Long (3*b) →
    ∃ L : Finset Item, (L.card:ℝ) ≤ exp b ∧ (∀ A ∈ L, A.allowed C b t) ∧
      ∀ f : Pt I.n → ℝ, Sparse I f → t/2 ≤ avg I.sites f →
        ∃ A ∈ L, ∃ V : Progressions I.n, Slice (b/100) I V ∧
          A.hit V (fun z => f z-(1+2*c)*avg I.sites f) (exp (-(b/100)))

lemma gain (hc : 0 < c) (hc' : c ≤ 1/4) (hd : δ ≤ c/4)
    (ht : 0 < t) {a : ℝ} (ha : (1-δ)*t ≤ a) : (1+c)*t ≤ (1+2*c)*a := by
  have he : 1+c ≤ (1+2*c)*(1-δ) := by
    nlinarith only [hc,hc',hd,mul_le_mul_of_nonneg_left hd hc.le]
  apply (mul_le_mul_of_nonneg_right he ht.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

lemma Item.reduce {A : Item} {f : Pt I.n → ℝ} {x : ℝ}
    (R : Candidate b I) (hn : (I.n:ℝ) ≤ b) (h : Sparse I f) (ht : 0 ≤ x)
    (hl : (1+c)*t ≤ x)
    (ha : A.hit R.V (fun z => f z-x) (exp (-(b/100)))) :
    A.hit R.inner (fun z => f z-(1+c)*t) (exp (-(b/100))/2) := by
  obtain ⟨g,hg⟩ := ha
  refine ⟨g,le_trans (score_retain R.V.present R.inner.present R.subset
    (exp_pos _).le (R.mass hn) ?_ hg) ?_⟩
  · intro z hz
    have hh := h.bounds z (R.fits.subset hz)
    have he : 0 ≤ g.test A.F z ∧ g.test A.F z ≤ 1 := A.F.cap _ _
    exact (mul_le_mul_of_nonneg_right (by linarith only [hh.2,ht] : f z-x ≤ 1)
      he.1).trans (by simpa using he.2)
  apply avg.mono
  exact fun z _ => mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) (A.F.cap _ _).1

end DI
end FourTerm
