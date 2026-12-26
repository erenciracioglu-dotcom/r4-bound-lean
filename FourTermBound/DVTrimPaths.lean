module

public import FourTermBound.DVAffineRoute
public import FourTermBound.DVBoundary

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

def allowance (I J : Box) (U : Fin I.n → ℕ) (ε : ℝ) :=
  ∀ i, (J.n:ℝ) * N * U i ≤ ε * I.H i

lemma move (hu : allowance (N:=N) I J U ε) (hN : ∀ j, J.H j ≤ N)
    (hv : V ∈ choices J.n U) {y : Pt J.n} (hy : y ∈ J.sites) (i : Fin I.n) :
    |(motion V y i:ℝ)| ≤ ε * I.H i := by
  change |((∑ j, y j * V i j : ℤ):ℝ)| ≤ _
  rw [Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hu i)
  have he : (J.n:ℝ) * N * U i = ∑ _j : Fin J.n, (N:ℝ)*U i := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
  rw [he]
  apply sum_le_sum
  intro j _
  obtain ⟨hl,hr⟩ := (J.mem _).mp hy j
  rw [Int.cast_mul,abs_mul,abs_of_nonneg (show 0 ≤ (y j:ℝ) by exact_mod_cast hl)]
  exact mul_le_mul (by exact_mod_cast hr.le.trans (Int.ofNat_le.mpr (hN j)))
    (by exact_mod_cast in_band.mp (directions.mp hv i j)) (abs_nonneg _) (Nat.cast_nonneg _)

def trim (I : Box) (ε : ℝ) (g : Pt I.n → ℝ) (x : Pt I.n) :=
  if x ∈ I.interior ε then g x else 0

lemma interior_sub (I : Box) (ε : ℝ) : I.interior ε ⊆ I.sites := by
  intro x hx
  rw [Box.interior,Fintype.mem_piFinset] at hx
  rw [I.mem]
  intro i
  have hh := mem_Ico.mp (hx i)
  omega

lemma translated_mean (hf : Sparse I f) (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    {y : Pt I.n} (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) :
    avg I.sites f - 2*ε*I.n ≤ avg I.sites (trim I ε (fun x => f (x+y))) := by
  have hu := Box.interior_shift_sum he he' hy f zero_le_one (fun x hx => (hf.bounds x hx).2)
  have ht : I.sites.filter (fun x => x ∈ I.interior ε) = I.interior ε := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨interior_sub I ε h,h⟩⟩
  have hp : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  simp only [avg,trim]
  rw [← sum_filter (fun x => x ∈ I.interior ε) (fun x => f (x+y)),ht]
  field_simp
  linarith only [hu]

end DI.Sample
end FourTerm
