module

public import FourTermBound.DVDFPenalized
public import FourTermBound.DVDFSeparatePiece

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

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

lemma Best.conditional (h : Best μ ν X a s k t w) (hu : u ⊆ s \ t) (hk : t.card+u.card ≤ k)
    (y : β → α) :
    amount μ (restricted ν μ X t w) X a u y ≤ 2^u.card * amount μ ν X a t w := by
  have he : t ⊆ s := h.sub
  have ht := union_subset he (hu.trans sdiff_subset)
  have hd : Disjoint t u := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hu hj)).2 hi
  have hh := h.top (t ∪ u) ht (by rwa [card_union_of_disjoint hd]) (both t w y)
  rw [score,score,combined hu,card_union_of_disjoint hd,pow_add,mul_comm ((2:ℝ)^t.card),
    ← div_div,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ (by positivity),mul_comm] at hh
  exact hh

lemma Best.small (h : Best μ ν X a s k t w) (hr : t.card+r ≤ k)
    (ha : ∀ x ∈ ν.atoms, 0 ≤ a x) :
    Small μ (restricted ν μ X t w) X (fun x => a x/amount μ ν X a t w) (s \ t) r := by
  intro u hu hk y
  have hh := (div_le_iff₀ h.positive).mpr (h.conditional hu
    (le_trans (Nat.add_le_add_left hk _) hr) y)
  rw [← divide,exact_amount] at hh
  apply le_trans _ hh
  apply mass_le
  intro x hx
  rw [abs_of_nonneg (div_nonneg (ha x hx) h.positive.le)]

omit [DecidableEq β] in
lemma Best.big (h : Best μ ν X a s k t w) :
    mass ν a ≤ amount μ ν X a t w := by
  exact h.large.trans (div_le_self h.positive.le (one_le_pow₀ (by norm_num)))

lemma two_power (r : ℕ) : exp ((r:ℝ)*(1/2)) ≤ 2^r := by
  have hh : exp (1/2) ≤ 2 := by
    have hm := add_one_le_exp (-(1/2))
    rw [exp_neg] at hm
    have ht := (le_inv_comm₀ (show (0:ℝ)<1/2 by norm_num) (exp_pos (1/2))).mp
      (show 1/2 ≤ (exp (1/2))⁻¹ by linarith only [hm])
    norm_num at ht
    exact ht
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hh _

omit [DecidableEq β] in
lemma Best.few (h : Best μ ν X a s k t w) (hb : 100 ≤ B)
    (hm : exp (-(20*B)) < mass ν a) (hc : Capped μ ν X s k)
    (ha : ∀ x ∈ ν.atoms, a x ≤ 1) : t.card ≤ ⌈100*B⌉₊ := by
  have ht := hm.trans_le h.large
  rw [score,lt_div_iff₀ (by positivity)] at ht
  have he := (mul_le_mul_of_nonneg_left (two_power t.card) (exp_pos _).le).trans_lt
    (ht.trans_le (hc.cap ha h.sub h.cost w))
  rw [← exp_add] at he
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  linarith only [he,add_one_le_exp (-(20*B)+(t.card:ℝ)*(1/2)),hb]

end Peel
end DF.Tensor
end FourTerm
