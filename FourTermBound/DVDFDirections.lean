module

public import FourTermBound.DVDFUniformShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Mixing
variable {G Y : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup Y] [Fintype Y] {m p q : ℕ}

variable {ι : Type}

lemma square_avg (s : Finset ι) (f : ι → ℝ) :
    (avg s f)^2 = avg s (fun i => avg s (fun j => f i*f j)) := by
  simp only [avg.mul,avg.mul_right,sq]

lemma direction_moment (s : Finset ι) (hs : s.Nonempty) (P : ι → Y →+ G)
    (h : ∀ i ∈ s, Function.Surjective (P i))
    (ht : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a, ∃ b, P i b = 0 ∧ P j b = a)
    (f : G → ℝ) (hf : avg univ f = 0) :
    avg univ (fun y => (avg s (fun i => f (P i y)))^2) =
      avg univ (fun x => f x ^ 2) / (s.card:ℝ) := by
  have hh i (hi : i ∈ s) :
      avg s (fun j => avg univ (fun y => f (P i y)*f (P j y))) =
        avg univ (fun x => f x^2) / (s.card:ℝ) := by
    rw [avg,sum_eq_single_of_mem i hi]
    · simp_rw [← sq]
      rw [uniform (P i) (h i hi) (fun x => f x^2)]
    exact fun j hj he => independent (P i) (P j) (ht _ hi _ hj he.symm) f f hf
  simp_rw [square_avg]
  rw [avg.commute]
  apply Eq.trans _ (avg.const hs _)
  apply avg.congr
  intro i hi
  rw [avg.commute]
  exact hh i hi

abbrev Family (G : Type) (m : ℕ) := G × (Fin m → G)

def evaluate (G : Type) [AddCommGroup G] (t : Fin m → Fin p) : Family G m →+ G where
  toFun y := y.1 + ∑ j, (t j).val • y.2 j
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,sum_add_distrib]
    abel

omit [Fintype G] in
lemma onto (t : Fin m → Fin p) : Function.Surjective (evaluate G t) := by
  intro a
  exact ⟨(a,0),by simp [evaluate]⟩

end DF.Mixing
end FourTerm
