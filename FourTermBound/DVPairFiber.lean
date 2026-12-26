module

public import FourTermBound.DVAffineRoute

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}

abbrev Pair := ℤ × ℤ
def square (u : ℕ) := band u ×ˢ band u
def primitive (N k : ℕ) (z : Pair) :=
  N ≤ z.1.natAbs*k ∧ z.1.gcd z.2 ≤ k

variable {z w y : Pair} {s : Finset Pair}

def value (z w : Pair) := z.1*w.1 + z.2*w.2

def index (z y w : Pair) := z.1.gcdA z.2*(w.2-y.2) - z.1.gcdB z.2*(w.1-y.1)

lemma index_eq (h : value z w = value z y) :
    z.1 * index z y w = (z.1.gcd z.2:ℤ) * (w.2-y.2) := by
  rw [Int.gcd_eq_gcd_ab,index]
  unfold value at h
  linear_combination -z.1.gcdB z.2 * h

lemma primitive.ne (h : primitive N k z) (hn : 0 < N) : z.1 ≠ 0 := by
  intro hz
  have hh := h.1
  rw [hz] at hh
  simp [hn.ne'] at hh

lemma index_inj {w' : Pair} (hz : z.1 ≠ 0)
    (h : value z w = value z y) (h' : value z w' = value z y)
    (he : index z y w = index z y w') : w = w' := by
  have hg : (z.1.gcd z.2:ℤ) ≠ 0 := by
    intro hh
    have hd := Int.gcd_dvd_left z.1 z.2
    rw [hh,zero_dvd_iff] at hd
    exact hz hd
  have hs : w.2 = w'.2 := by
    have hx : w.2-y.2 = w'.2-y.2 := by
      apply mul_left_cancel₀ hg
      rw [← index_eq h,← index_eq h',he]
    omega
  unfold value at h h'
  rw [hs] at h
  exact Prod.ext (mul_left_cancel₀ hz (add_right_cancel (h.trans h'.symm))) hs

lemma index_cap (h : value z w = value z y) (hz : z.1 ≠ 0)
    (hw : w ∈ square u) (hy : y ∈ square u) :
    index z y w ∈ band (z.1.gcd z.2 * (2*u) / z.1.natAbs) := by
  rw [in_band,← Int.natCast_natAbs,Int.ofNat_le,Nat.le_div_iff_mul_le (by omega),mul_comm,
    ← Int.natAbs_mul,index_eq h,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_le_mul_left
  have hw' := in_band.mp (mem_product.mp hw).2
  have hy' := in_band.mp (mem_product.mp hy).2
  rw [abs_le] at hw' hy'
  omega

theorem fiber_size (hz : z.1 ≠ 0) (hs : s ⊆ square u)
    (he : ∀ w ∈ s, ∀ y ∈ s, value z w = value z y) :
    s.card ≤ 2 * (z.1.gcd z.2 * (2*u) / z.1.natAbs) + 1 := by
  rcases s.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  rw [← band_size]
  exact card_le_card_of_injOn (index z y)
    (fun _ hw => index_cap (he _ hw _ hy) hz (hs hw) (hs hy))
    (fun _ hw _ hw' => index_inj hz (he _ hw _ hy) (he _ hw' _ hy))

end DG
end FourTerm
