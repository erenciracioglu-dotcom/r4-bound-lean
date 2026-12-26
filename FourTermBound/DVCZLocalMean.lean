module

public import FourTermBound.DVCZReturn
public import FourTermBound.DVCZPotMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

omit [Fintype G] in
lemma density_smooth (A V : Finset G) (b : ℝ) (z : G) :
    localD V A z / density A b = b * smooth (mass A) V z := by
  unfold localD density Optimize.smooth mass ShiftRoth.avg
  rw [← sum_div,sum_flag]
  unfold piece
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

omit [Fintype G] in
lemma piece_empty (h : Covers P A V) (hx : x ∉ P) : piece V A x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  exact hx (by simpa using h _ hv u hu)

lemma sum_square (h : Covers P A V) (b : ℝ) :
    ∑ x ∈ P, (localD V A x / density A b)^2 =
      b^2 * ∑ x, smooth (mass A) V x ^ 2 := by
  apply Eq.trans (sum_subset (subset_univ P) (f:=fun x => (localD V A x / density A b)^2)
    (fun x _ hx => by simp [localD,piece_empty h hx,density,size]))
  simp only [density_smooth,mul_pow,mul_sum]

lemma Lifted.variance (hl : Lifted A V b r m) (hc : Covers P A V) (hp : P.Nonempty)
    (hb : 0 < b) (hd : (1+d)*size P ≤ (1+1/(200*m))*b) :
    1+d ≤ av P (fun x => (localD V A x / density A b)^2) := by
  rw [ShiftRoth.avg,le_div_iff₀ (size_pos.mpr hp),sum_square hc]
  apply hd.trans
  linarith only [mul_le_mul_of_nonneg_right hl.1 hb.le]

lemma Lifted.highest (h : Lifted A V b r m) :
    ∃ x, exp (r/(100*m)) ≤ localD V A x / density A b := by
  simp only [density_smooth]
  exact h.2

lemma avg_reflect (hv : V.Nonempty) (C P : Finset G) (s : G) :
    av P (fun x => localD V C (s-x)) ≤ density C (size P) := by
  have h : Covers univ C V := fun _ _ _ _ => mem_univ _
  apply div_le_div_of_nonneg_right _ (size_nonneg _)
  rw [← sum_local h hv]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ P)
    (f:=fun x => localD V C (s-x)) (fun _ _ _ => local_nn _ _ _))
  simp only [sub_eq_add_neg]
  exact (Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addLeft s)) (localD V C)).le

omit [Fintype G] [AddCommGroup G] in
lemma density_anti (A : Finset G) (hb : 0 < b) (hh : b ≤ a) :
    density A a ≤ density A b := div_le_div_of_nonneg_left (size_nonneg _) hb hh

end CZ
end FourTerm
