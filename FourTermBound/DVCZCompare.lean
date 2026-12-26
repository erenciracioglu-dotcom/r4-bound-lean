module

public import FourTermBound.DVCZSift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {B : Finset G} {t c η : ℝ} {f g : G → ℝ} {k : ℕ}


def conv (f g : G → ℝ) (z : G) := ∑ y, f (z-y)*g y

def raw (U : Finset G) (f : G → ℝ) (n : ℕ) :=
  pairSum U U (fun x y => (f (x-y))^n)

def power (U : Finset G) (b : ℝ) (f : G → ℝ) (n : ℕ) :=
  raw U (fun x => b*f x) n

omit [AddCommGroup G] in
lemma gram (U : Finset G) (f g : G → G → ℝ) (n : ℕ) :
    pairSum U U (fun i j => (innerM f g i j)^n)^2 ≤
      pairSum U U (fun i j => (innerM f f i j)^n) *
      pairSum U U (fun i j => (innerM g g i j)^n) := by
  rw [tensor_pair,tensor_pair,tensor_pair]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq (seqs (univ : Finset G) n)
    (feature U f n) (feature U g n)

lemma raw_compare (U : Finset G) (f g : G → ℝ) (n : ℕ) :
    raw U (conv f g) n ^ 2 ≤ raw U (diffK f) n * raw U (diffK g) n := by
  let M := fun i z => f (i + -z)
  let N := fun i z => g (-i+z)
  have h₁ (i j) : innerM M M i j = diffK f (i-j) := by
    rw [← diff_inner]
    exact Equiv.sum_comp (Equiv.neg G) (fun t => f (i+t)*f (j+t))
  have h₂ (i j) : innerM N N i j = diffK g (i-j) := by
    change innerM (fun i z => g (i+z)) (fun i z => g (i+z)) (-i) (-j) = _
    rw [diff_inner,show -i - -j = j-i by abel,diff_even]
  have h₃ (i j) : innerM M N i j = conv f g (i-j) := by
    unfold conv
    rw [← Equiv.sum_comp (Equiv.addLeft (-j)) (fun x => f (i-j-x)*g x)]
    apply sum_congr rfl
    intro z _
    change f (i + -z)*g (-j+z) = f (i-j-(-j+z))*g (-j+z)
    rw [show i-j-(-j+z)=i + -z by abel]
  simpa only [raw,h₁,h₂,h₃] using gram U M N n

lemma compare (U : Finset G) (b : ℝ) (f g : G → ℝ) (n : ℕ) :
    power U b (conv f g) n ^ 2 ≤ power U b (diffK f) n * power U b (diffK g) n := by
  have he (w : G → ℝ) : power U b w n = b^n * raw U w n := by
    simp only [power,raw,mul_pow,pair_mul]
  rw [he,he,he,mul_pow,mul_mul_mul_comm (b^n) _ (b^n),← sq]
  exact mul_le_mul_of_nonneg_left (raw_compare U f g n) (sq_nonneg _)

end CZ
end FourTerm
