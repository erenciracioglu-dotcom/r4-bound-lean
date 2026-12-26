module

public import FourTermBound.DVDISlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN.Parts
variable {n q M : ℕ}

/-- Start indices and common length for the subprogressions along one
axis. The period q is measured in the old index, before multiplying by
the old common step. Large sides leave space at each end for the
closed half-step intervals. -/
structure Blocks (n q M : ℕ) where
  starts : Finset ℕ
  len : ℕ
  positive : 0 < len
  last : ∀ r ∈ starts, r + q*(len-1) < n
  long : M^4 ≤ n → ∀ r ∈ starts, q ≤ r ∧ r + q*len ≤ n
  disjoint : ∀ r ∈ starts, ∀ s ∈ starts, (q:ℤ) ∣ (r:ℤ)-s →
    r ≤ s + q*len → s ≤ r + q*len → r = s ∨ (len = 1 ∧ n < M^4)
  mesh : n < M^4 ∧ len = 1 ∨ q*len*M ≤ n
  length : n ≤ M^4 * len
  keep : (1-(M:ℝ)⁻¹)*n ≤ starts.card*(len:ℝ)

variable (hM : 100 ≤ M) (hq : 0 < q) (hqM : q ≤ M) (hn : M^4 ≤ n)

def small (hs : n < M^4) : Blocks n q M where
  starts := range n
  len := 1
  positive := by decide
  last _ h := by simpa using mem_range.mp h
  long h := False.elim (hs.not_ge h)
  disjoint _ _ _ _ _ _ _ := Or.inr ⟨rfl,hs⟩
  mesh := Or.inl ⟨hs,rfl⟩
  length := by simpa using hs.le
  keep := by
    rw [card_range,Nat.cast_one,mul_one]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (by positivity))

def start (q l : ℕ) (z : ℕ × ℕ) := q * (1 + z.1*(l+1)) + z.2
def pool (q l M : ℕ) := ((range M) ×ˢ (range q)).image (start q l)

variable {x y : ℕ × ℕ} {l : ℕ}
lemma digits (hx : x.2 < q) (hy : y.2 < q)
    (hd : (q:ℤ) ∣ (start q l x:ℤ) - start q l y) : x.2 = y.2 := by
  have hx' : (start q l x:ℤ) % q = x.2 := by
    rw [start,Nat.cast_add,Nat.cast_mul,Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hy' : (start q l y:ℤ) % q = y.2 := by
    rw [start,Nat.cast_add,Nat.cast_mul,Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have he := (Int.modEq_iff_dvd.mpr hd : Int.ModEq q (start q l y) (start q l x))
  rw [Int.ModEq,hx',hy'] at he
  omega

include hq
lemma order (h₂ : x.2 = y.2) (hx : start q l x ≤ start q l y + q*l) : x.1 ≤ y.1 := by
  by_contra! h
  have hi := Nat.mul_le_mul_right (l+1) (show y.1+1 ≤ x.1 by omega)
  have ht := Nat.mul_le_mul_left q hi
  unfold start at hx
  nlinarith only [hq,ht,hx,h₂]

lemma separate (hx : x.2 < q) (hy : y.2 < q)
    (hd : (q:ℤ) ∣ (start q l x:ℤ)-start q l y)
    (hl : start q l x ≤ start q l y + q*l) (hr : start q l y ≤ start q l x + q*l) :
    x = y := by
  have he := digits hx hy hd
  exact Prod.ext (le_antisymm (order hq he hl) (order hq he.symm hr)) he

end DN.Parts
end FourTerm
