module

public import FourTermBound.DVProgBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

def length (m : ℕ) (s : ℝ) := 2*(⌊s*m⌋:ℝ)+1

lemma length_ge (m : ℕ) (hs : 0 ≤ s) : 1 ≤ length m s := by
  have ha : (0:ℤ) ≤ ⌊s*m⌋ := Int.floor_nonneg.mpr (by positivity)
  unfold length
  linarith only [show (0:ℝ) ≤ ⌊s*m⌋ by exact_mod_cast ha]

lemma length_one (m : ℕ) : length m 1 = 2*(m:ℝ)+1 := by
  simp only [length,one_mul,Int.floor_natCast,Int.cast_natCast]

lemma length_cap (m : ℕ) (hs : 0 ≤ s) : length m (1+s) ≤ (1+s)*length m 1 := by
  rw [length_one,length]
  linarith only [Int.floor_le ((1+s)*m),hs]

lemma count (M : Fin d → ℕ) (hs : 0 ≤ s) :
    ((box M s).card:ℝ) = ∏ i, length (M i) s := by
  rw [box,Fintype.card_piFinset,Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  have h0 : (0:ℤ) ≤ ⌊s*M i⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega),
    Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_one,length]
  ring

lemma count_cap (hm : ∀ i, 0 < M i) :
    ((box M 1).card:ℝ) ≤ 3^d*∏ i, (M i:ℝ) := by
  rw [count M zero_le_one]
  have hh (i) : length (M i) 1 ≤ 3*(M i:ℝ) := by
    rw [length_one]
    linarith only [show (1:ℝ) ≤ M i by exact_mod_cast hm i]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (length_ge (M i) zero_le_one))
      (fun i _ => hh i)

lemma outer_count (M : Fin d → ℕ) (hs : 0 ≤ s) :
    ((box M (1+s)).card:ℝ) ≤ (1+s)^d*(box M 1).card := by
  rw [count M (add_nonneg zero_le_one hs),count M zero_le_one]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans
      (length_ge (M i) (add_nonneg zero_le_one hs))) (fun i _ => length_cap (M i) hs)

end DG.Progression
end FourTerm
