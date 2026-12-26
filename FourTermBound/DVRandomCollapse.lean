module

public import FourTermBound.DVRandomMinor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

variable [Fact q.Prime]

lemma collapse_add (u : Vec q n) (X Y : Table q n l) :
    collapse (X+Y) u = collapse X u + collapse Y u := by
  funext j
  simp [collapse,mul_add,sum_add_distrib]

lemma collapse_onto {u : Vec q n} (hu : u ≠ 0) :
    Function.Surjective fun X : Table q n l => collapse X u := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  intro x
  refine ⟨fun t j => if t = i then (u i)⁻¹*x j else 0,?_⟩
  funext j
  simp only [collapse,mul_ite,mul_zero,Fintype.sum_ite_eq',← mul_assoc,mul_inv_cancel₀ hi,one_mul]

abbrev Cube (q a n l : ℕ) := Fin a → Table q n l

def combination (Y : Cube q a n l) (b : Vec q a) : Table q n l :=
  fun i j => ∑ t, b t * Y t i j

lemma combination_add (b : Vec q a) (X Y : Cube q a n l) :
    combination (X+Y) b = combination X b + combination Y b := by
  funext i j
  simp [combination,mul_add,sum_add_distrib]

lemma combination_onto {b : Vec q a} (hb : b ≠ 0) :
    Function.Surjective fun Y : Cube q a n l => combination Y b := by
  obtain ⟨t,ht⟩ : ∃ t, b t ≠ 0 := by
    by_contra! hh
    exact hb (funext hh)
  intro X
  refine ⟨fun v i j => if v = t then (b t)⁻¹*X i j else 0,?_⟩
  funext i j
  simp only [combination,mul_ite,mul_zero,Fintype.sum_ite_eq',← mul_assoc,mul_inv_cancel₀ ht,one_mul]

end Random
end DQ
end FourTerm
