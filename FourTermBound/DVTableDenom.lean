module

public import FourTermBound.DVCoeffTable

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


variable {j : Fin J.n} {X : Line n f}


open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}


namespace Table
variable (A : Table M X V N L)

def common := ∏ i, ∏ l, A.q i l
def ints (i : Fin f) (l : Fin n) : ℤ :=
  ((A.common / A.q i l:ℕ):ℤ) * A.z i l
def discrete (i : Fin f) (l : Fin n) : ℝ := (A.z i l:ℝ)/A.q i l
def error (i : Fin f) (l : Fin n) := masked M X i l - A.discrete i l

lemma positive : 0 < A.common :=
  prod_pos fun i _ => prod_pos fun l _ => A.pos i l

lemma divides (i : Fin f) (l : Fin n) : A.q i l ∣ A.common :=
  (dvd_prod_of_mem (A.q i) (mem_univ l)).trans
    (dvd_prod_of_mem (fun j => ∏ l, A.q j l) (mem_univ i))

lemma denom : (A.common:ℝ) ≤ exp (f*(n*(7*L))) := by
  rw [common,Nat.cast_prod,exp_nat_mul]
  rw [show (exp (n*(7*L)))^f = ∏ _i : Fin f, exp (n*(7*L)) by simp]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i _
  rw [Nat.cast_prod]
  simpa only [prod_const,card_univ,Fintype.card_fin,exp_nat_mul] using
    prod_le_prod₀ (s:=univ) (fun l _ => Nat.cast_nonneg (α:=ℝ) (A.q i l))
      (fun l _ => A.short i l)

lemma clears (i : Fin f) (l : Fin n) :
    A.discrete i l = (A.ints i l:ℝ)/A.common := by
  have h₁ := A.positive
  have h₂ := A.pos i l
  have he : ((A.common / A.q i l:ℕ):ℝ)*A.q i l = A.common := by
    exact_mod_cast Nat.div_mul_cancel (A.divides i l)
  rw [discrete,ints,Int.cast_mul,Int.cast_natCast,div_eq_div_iff (by positivity) (by positivity)]
  rw [← he]
  ring

lemma frac : Fractions A.common (realLine A.discrete) := by
  refine ⟨Smoothing.linear A.ints,fun x => funext fun i => ?_,fun _ _ _ h => h.linear _⟩
  change (∑ l, A.discrete i l * x l) = (Smoothing.linear A.ints x i:ℝ) / A.common
  simp only [Smoothing.linear,Int.cast_sum,Int.cast_mul,Finset.sum_div,A.clears,div_mul_eq_mul_div]

end Table

end DH
end FourTerm
