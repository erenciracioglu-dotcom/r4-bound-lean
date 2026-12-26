module

public import FourTermBound.DVDHSlices
public import FourTermBound.DVDHLocal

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


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

abbrev OptionSet (A : DI.Item) (m : ℕ) := DN.Menu.Key A.d A.k × Progressions m

def options (A : DI.Item) (S : Progressions m) : Finset (OptionSet A m) :=
  keys A.d A.k H ×ˢ allSlices hh.many S

include hh

lemma short_list (S : Progressions m) :
    ((allSlices hh.many S).card:ℝ) ≤ exp (r+m*r) := by
  have hp : 1 ≤ (pieces H:ℝ) := by exact_mod_cast
    (show 1 ≤ pieces H by linarith only [hh.many])
  have hm : (pieces H:ℝ)^4 ≤ exp r :=
    (le_mul_of_one_le_left (by positivity) (one_le_exp
      (show 0 ≤ b by linarith only [hh.big]))).trans hh.partition
  apply (Nat.cast_le.mpr (count hh.many S)).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,exp_add,exp_nat_mul]
  exact mul_le_mul ((le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0)).trans hm)
    (pow_le_pow_left₀ (by positivity) hm _) (by positivity) (exp_pos _).le

lemma finite_price (S : Progressions m) (hf : Data A.F b) :
    ((options hh A S).card:ℝ) ≤ exp (r+(r+m*r)) := by
  have he : 505*H*b ≤ r :=
    (mul_le_mul_of_nonneg_right
      (by linarith only [hh.large] : 505*H ≤ 1000*H)
      (by linarith only [hh.big] : 0 ≤ b)).trans hh.room
  rw [options,card_product,Nat.cast_mul,exp_add]
  exact mul_le_mul ((key_bound hh hf.horiz hf.central).trans (exp_monotone he))
    (short_list hh S) (Nat.cast_nonneg _) (exp_pos _).le

include hv in
lemma option_fits {o : OptionSet A J.n} (h : o ∈ options hh A V) : DI.Slice r J o.2 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_product.mp h).2
  obtain ⟨x,hx,he⟩ := mem_image.mp hi
  rw [← he]
  exact Plan.fits _ hx hv hh.partition

def logBound (b : ℝ) := b^185000

omit hh in
lemma budget_bound (hb : 100 ≤ b) : Budget b (logBound b) (b^190000) := by
  have hp : 1 ≤ b := by linarith only [hb]
  refine ⟨hb,pow_le_pow_right₀ hp (by decide : (5:ℕ) ≤ 185000),?_⟩
  unfold logBound
  calc
    _ = 1000 * b^185001 := by rw [mul_assoc,← pow_succ]
    _ ≤ b^2 * b^185001 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hb]) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hp (by decide)

end DH
end FourTerm
