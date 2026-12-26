module

public import FourTermBound.DVChunkSizes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN.Parts
variable {n q M : ℕ}

variable (hM : 100 ≤ M) (hq : 0 < q) (hqM : q ≤ M) (hn : M^4 ≤ n)

variable {x y : ℕ × ℕ} {l : ℕ}


include hM hq hqM hn
lemma full_length :
    n ≤ M^4 * size n q M := by
  obtain ⟨hl,_,hu⟩ := size_bounds hM hq hqM hn
  have ht : 4 ≤ M^2 := by nlinarith
  refine hu.le.trans ?_
  calc
    M*q*(size n q M + 3) ≤ M*M*(size n q M * M^2) := by
      have he := Nat.mul_le_mul_left (size n q M) ht
      gcongr
      omega
    _ = M^4 * size n q M := by ring

lemma portion :
    (1-(M:ℝ)⁻¹)*n ≤ (pool q (size n q M) M).card*(size n q M:ℝ) := by
  have ht := room hM hqM hn
  have hu := (size_bounds hM hq hqM hn).2.2
  rw [pool_size hq]
  have hm : (3:ℝ) * ((M:ℝ)*q) * M ≤ n := by exact_mod_cast ht
  have hh : (n:ℝ) < (M:ℝ)*q*((size n q M:ℝ)+3) := by exact_mod_cast hu
  have hs : (3:ℝ)*((M:ℝ)*q) ≤ (M:ℝ)⁻¹ * n := by
    rw [mul_comm (M:ℝ)⁻¹,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact hm
  rw [Nat.cast_mul]
  linarith only [hs,hh]

def big (hM : 100 ≤ M) (hq : 0 < q) (hqM : q ≤ M) (hn : M^4 ≤ n) : Blocks n q M where
  starts := pool q (size n q M) M
  len := size n q M
  positive := (size_bounds hM hq hqM hn).1
  last r hr := by
    have ht := (pool_fit hr).2.trans (size_bounds hM hq hqM hn).2.1
    have he := (size_bounds hM hq hqM hn).1
    exact lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (by omega) hq) r) ht
  long _ _ hr := ⟨(pool_fit hr).1,(pool_fit hr).2.trans (size_bounds hM hq hqM hn).2.1⟩
  disjoint _ hr _ hs hd hl hu := Or.inl (pool_sep hr hs hd hl hu)
  mesh := Or.inr (by
    have he := (size_bounds hM hq hqM hn).2.1
    nlinarith only [he])
  length := full_length hM hq hqM hn
  keep := portion hM hq hqM hn

def split (n : ℕ) (hM : 100 ≤ M) (hq : 0 < q) (hqM : q ≤ M) : Blocks n q M :=
  if h : M^4 ≤ n then big hM hq hqM h else small hM (lt_of_not_ge h)

end DN.Parts
end FourTerm
