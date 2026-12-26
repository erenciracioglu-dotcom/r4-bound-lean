module

public import FourTermBound.DVColumnChance
public import FourTermBound.DVRedraw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}

lemma diameter (s : Finset ℤ) (hr : 0 ≤ r)
    (h : ∀ x ∈ s, ∀ y ∈ s, (x:ℝ)-y ≤ r) : (s.card:ℝ) ≤ r+1 := by
  by_cases hs : s.Nonempty
  · have hx := s.max'_mem hs
    have hy := s.min'_mem hs
    have hi := card_le_card (show s ⊆ Icc (s.min' hs) (s.max' hs) from
      fun z hz => mem_Icc.mpr ⟨s.min'_le z hz,s.le_max' z hz⟩)
    rw [Int.card_Icc] at hi
    have ht : (s.card:ℤ) ≤ s.max' hs - s.min' hs + 1 := by
      have := s.min'_le _ hx
      omega
    have hu : (s.card:ℝ) ≤ (s.max' hs:ℝ) - s.min' hs + 1 := by exact_mod_cast ht
    linarith only [hu,h _ hx _ hy]
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  linarith only [hr]

lemma thin {f : ℤ → ℤ} {c : ℤ} (hr : 0 < r) (hε : 0 < ε) (hL : 1 ≤ ε*L)
    (h : ∀ a b, f a - f b = (a-b)*c) (hc : r ≤ |(c:ℝ)|) :
    freq (band L) (fun a => |(f a:ℝ)| < ε*L*r) ≤ 2*ε := by
  let S := (band L).filter fun a => |(f a:ℝ)| < ε*L*r
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) : (x:ℝ)-y ≤ 2*(ε*L) := by
    have hh : (f x:ℝ)-f y = ((x:ℝ)-y)*c := by exact_mod_cast h x y
    have hu := (abs_sub (f x:ℝ) (f y:ℝ)).trans (add_le_add
      (mem_filter.mp hx).2.le (mem_filter.mp hy).2.le)
    rw [hh,abs_mul] at hu
    apply (mul_le_mul_iff_left₀ hr).mp
    have ht := mul_le_mul (le_abs_self ((x:ℝ)-y)) hc hr.le (abs_nonneg _)
    linarith only [ht,hu]
  rw [freq.eq,band_size,div_le_iff₀ (by positivity)]
  change (S.card:ℝ) ≤ _
  push_cast
  linarith only [diameter S (by positivity) hd,hL,hε]

end Count
end Cubes
end FourTerm
