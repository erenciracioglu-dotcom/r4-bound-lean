module

public import FourTermBound.DVPairRectangle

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

def Approx (S A u : ℝ) := ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ) ≤ A ∧ S*|q*u-z| ≤ A

lemma Approx.mono {u : ℝ} (h : Approx S a u) (h' : a ≤ b) : Approx S b u := by
  obtain ⟨q,z,h₁,h₂,h₃⟩ := h
  exact ⟨q,z,h₁,h₂.trans h',h₃.trans h'⟩

lemma trivial_approx (hS : 1 ≤ S) (h : S ≤ t) (x : ℝ) : Approx S t x := by
  refine ⟨1,⌊x⌋,by decide,by simpa using hS.trans h,?_⟩
  rw [Nat.cast_one,one_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  exact (mul_le_of_le_one_right (by linarith) (by linarith [Int.lt_floor_add_one x])).trans h

lemma pair_approx (ha : 100 ≤ a) (hb : 0 ≤ b) (hS : 1 ≤ S)
    (hL : S ≤ exp (4*a) * (L:ℝ)^2)
    (hs : s.Nonempty) (ht : t'.Nonempty) (hi : s ⊆ pool j L)
    (hi' : t' ⊆ pool j L) (p : ((pool j L).card:ℝ) ≤ exp (8*a)*s.card)
    (p' : ((pool j L).card:ℝ) ≤ exp (8*a)*t'.card)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (h : exp (-b) ≤ ‖bilinear s t' ν f g‖) (i : Pos j) :
    Approx S (exp (300*(a+b))) (ν i) := by
  let M : ℝ := ((2*L+1:ℕ):ℝ)
  have hm : (L:ℝ) ≤ M := by unfold M; push_cast; linarith
  have hu := hL.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (exp_pos _).le)
  by_cases hl : exp (40*(a+b))^3 ≤ M
  · obtain ⟨q,z,hq,hq',hr⟩ := inv ha hb (gate_cap hf s) (gate_cap hg t')
      (lift_gate hs ht hi hi' p p' h) hl i
    refine ⟨q,z,hq,hq'.trans ?_,?_⟩
    · apply (mul_le_mul_of_nonneg_right
        (show 2 ≤ exp a by linarith [add_one_le_exp a]) (exp_pos _).le).trans
      rw [← exp_add]
      exact exp_monotone (by linarith)
    apply (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hr (exp_pos _).le).trans
    rw [← exp_nat_mul,← exp_add]
    exact exp_monotone (by push_cast; linarith)
  apply trivial_approx hS (hu.trans _)
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hm) (le_of_not_ge hl) 2) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  exact exp_monotone (by push_cast; linarith)

end Series
end Cubes
end FourTerm
