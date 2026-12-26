module

public import FourTermBound.DVTrimPaths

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

def value (J : Box) (f : Pt n → ℝ) (P : Path n J.n) := avg J.sites (f ∘ site P)

def restricted (I J : Box) (ε : ℝ) (f : Pt I.n → ℝ) (P : Path I.n J.n) :=
  if P.2 ∈ I.interior ε then value J f P else 0

lemma entry (I J : Box) (ε : ℝ) (f : Pt I.n → ℝ) (P : Path I.n J.n) :
    restricted I J ε f P =
      avg J.sites (fun y => trim I ε (fun x => f (x+motion P.1 y)) P.2) := by
  by_cases h : P.2 ∈ I.interior ε
  · simp only [restricted,trim,ite_eq_left h]
    rfl
  simp only [restricted,trim,ite_eq_right h]
  exact (avg.const ⟨_,J.origin⟩ _).symm

lemma min_avg {α : Type} {s : Finset α} {g : α → ℝ} (hs : s.Nonempty)
    (h : ∀ x ∈ s, a ≤ g x) : a ≤ avg s g :=
  (avg.const hs a).symm.le.trans (avg.mono h)

theorem mean (hu : allowance (N:=N) I J U ε) (hN : ∀ j, J.H j ≤ N)
    (hf : Sparse I f) (he : 0 ≤ ε) (he' : ε ≤ 1/10) :
    avg I.sites f - 2*ε*I.n ≤ (rule I J.n U).apply (restricted I J ε f) := by
  rw [path_avg]
  apply min_avg ⟨_,stopped J.n U⟩
  intro V hv
  simp_rw [entry]
  rw [avg.commute]
  apply min_avg ⟨_,J.origin⟩
  intro y hy
  exact translated_mean hf he he' (move hu hN hv hy)

def reaches (I J : Box) (f : Pt I.n → ℝ) (c : ℝ) (P : Path I.n J.n) :=
  (∀ y ∈ J.sites, site P y ∈ I.sites) ∧ (1-c)*avg I.sites f ≤ value J f P

lemma inside (hu : allowance (N:=N) I J U ε) (hN : ∀ j, J.H j ≤ N)
    (hp : P ∈ (rule I J.n U).nodes) (hx : P.2 ∈ I.interior ε)
    (y : Pt J.n) (hy : y ∈ J.sites) : site P y ∈ I.sites :=
  Box.translated hx (move hu hN (supported.mp hp).1 hy)

lemma capped (hf : Sparse I f) (hi : ∀ y ∈ J.sites, site P y ∈ I.sites) :
    value J f P ≤ 1 :=
  avg.bound ⟨_,J.origin⟩ fun y hy => (hf.bounds _ (hi y hy)).2

end DI.Sample
end FourTerm
