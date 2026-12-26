module

public import FourTermBound.DVDFDual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

def cylinder (μ : β → Measure α) (X : Ω → β → α) (t : Finset β)
    (w : β → α) (x : Ω) :=
  ∏ i ∈ t, spike (μ i) (w i) (X x i)

def Small (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ)
    (s : Finset β) (k : ℕ) : Prop :=
  ∀ t ⊆ s, t.card ≤ k → ∀ w, mass ν (fun x => |a x| * cylinder μ X t w x) ≤ 2^t.card

def freeze (μ : β → Measure α) (X : Ω → β → α) (a : Ω → ℝ)
    (i : β) (b : α) (x : Ω) :=
  a x * kernel (μ i) (X x i) b / 3

omit [DecidableEq β] in
lemma Small.abs_bound (h : Small μ ν X a s k) (w : β → α) :
    mass ν (fun x => |a x|) ≤ 1 := by
  simpa only [cylinder,prod_empty,mul_one,card_empty,pow_zero] using
    h ∅ (empty_subset _) (by simp) w

lemma Small.restrict (h : Small μ ν X a s k) (hi : i ∈ s) (hk : 0 < k) (b : α) :
    Small μ ν X (freeze μ X a i b) (s.erase i) (k-1) := by
  intro t ht hl w
  have hn : i ∉ t := fun he => notMem_erase i s (ht he)
  have hs := ht.trans (erase_subset i s)
  have h1 := h t hs (by omega) w
  have h2 := h (insert i t) (insert_subset hi hs) (by rw [card_insert_of_notMem hn]; omega)
    (update w i b)
  rw [card_insert_of_notMem hn,pow_succ] at h2
  have hh (x : Ω) : cylinder μ X (insert i t) (update w i b) x =
      spike (μ i) b (X x i) * cylinder μ X t w x := by
    rw [cylinder,prod_insert hn,update_self]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [update_of_ne (show j ≠ i from fun he => hn (he ▸ hj))]
  simp_rw [hh] at h2
  have hd : 3 * mass ν (fun x => |freeze μ X a i b x| * cylinder μ X t w x) ≤
      mass ν (fun x => |a x| * (spike (μ i) b (X x i)*cylinder μ X t w x)) +
        mass ν (fun x => |a x| * cylinder μ X t w x) := by
    rw [← weight_move,mass,mass,mass,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ν.pos _ hx)
    have hp : 0 ≤ cylinder μ X t w x := prod_nonneg fun j _ => spike_pos _ _ _
    simp only [freeze,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
      kernel_swap (μ i) (X x i) b]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kernel_cap (μ i) b (X x i)) (abs_nonneg (a x))) hp]
  linarith only [hd,h1,h2]

end DF.Tensor
end FourTerm
