module

public import FourTermBound.DVSeriesPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

lemma product_move {α : Type} {s : Finset α} {x y : α → ℂ} {r : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1)
    (he : ∀ i ∈ s, ‖x i-y i‖ ≤ r) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ s.card * r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have h₁ := ih (fun k hk => hx k (mem_insert_of_mem hk))
      (fun k hk => hy k (mem_insert_of_mem hk)) (fun k hk => he k (mem_insert_of_mem hk))
    have h₂ : ‖∏ k ∈ u, y k‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k hk => hy k (mem_insert_of_mem hk))
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show x i * (∏ k ∈ u, x k) - y i * (∏ k ∈ u, y k) =
      x i * ((∏ k ∈ u, x k)-(∏ k ∈ u, y k)) + (x i-y i)*(∏ k ∈ u, y k) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hx i (mem_insert_self _ _))).trans h₁)
      ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans (he i (mem_insert_self _ _)))

lemma minor_wave {x : ℝ} {z u v : ℤ}
    (hq : 0 < q) (he : S*|q*x-z| ≤ A) (_hS : 0 ≤ S) (ht : 0 ≤ t)
    (hd : (q:ℤ) ∣ u-v) (hu : |(u:ℝ)-v| ≤ S*t) :
    ‖wave (x*u) - wave (x*v)‖ ≤ 8*A*t := by
  obtain ⟨m,hm⟩ := hd
  have hm' : (u:ℝ)-v = q*(m:ℝ) := by exact_mod_cast hm
  rw [hm',abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at hu
  have hb := (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (q:ℝ) by exact_mod_cast hq)).trans hu
  have hv : wave (x*v) = wave (x*v + (↑(z*m):ℝ)) := by rw [wave.add,wave.integer,mul_one]
  rw [hv]
  apply (wave.variation _ _).trans
  rw [Int.cast_mul,show x*u-(x*v+z*m) = (q*x-z)*m by
    rw [sub_add_eq_sub_sub,← mul_sub,hm']; ring,abs_mul,mul_assoc 8 A]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
  rw [← mul_assoc,mul_comm _ S]
  exact mul_le_mul_of_nonneg_right he ht

end Series
end Cubes
end FourTerm
