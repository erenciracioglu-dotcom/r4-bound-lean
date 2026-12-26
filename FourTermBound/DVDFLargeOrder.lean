module

public import FourTermBound.DVDFOrthogonal
public import FourTermBound.DVDFProductRoom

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

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

variable [Fintype β] {S : Finset κ} {j : κ}

variable {F : (κ → β × α) → ℝ} {v u : κ → β}

variable {B : ℝ}

lemma high_error (hb : 100 ≤ B) (hk : (k:ℝ) ≤ 2*B^16)
    (hn : 0 ≤ L) (ht : L ≤ exp (B^2)) :
    L^(2*k) * (exp (-(B^19))*(exp (B^2)^(k+1))^2) ≤ exp (-(B^19)/2) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ht _) (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have hh : 100*B^18 ≤ B^19 := by
    rw [show B^19=B*B^18 by ring]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hp := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (2:ℕ) ≤ 18)
  linarith only [hh,hp,mul_le_mul_of_nonneg_right hk (sq_nonneg B),show 0 ≤ B^18 by positivity]

lemma high_size (hb : 100 ≤ B) (hk : (k:ℝ) ≤ 2*B^16) : 2*k ≤ ⌊B^17⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat,show B^17=B*B^16 by ring]
  linarith only [hk,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^16 by positivity),
    show 0 ≤ B^16 by positivity]

omit [DecidableEq κ] in
lemma Accuracy.slots (h : Accuracy μ ν X B) (ha : mass ν (fun x => |a x|) ≤ exp (B^2))
    (H : (κ → β) → Prop) :
    Slots (array μ ν X a H) (exp (B^2)^(Fintype.card κ+1)) := by
  intro v w
  rw [entry,array_read]
  split
  · apply (abs_mass _ _).trans
    apply le_trans _ (show mass ν (fun x => exp (B^2)^Fintype.card κ * |a x|) ≤
        exp (B^2)^(Fintype.card κ+1) by
      rw [weight_move,pow_succ]; exact mul_le_mul_of_nonneg_left ha (by positivity))
    apply mass_le
    intro x _
    rw [abs_mul,mul_comm,feature,abs_prod]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (prod_le_prod₀ (g:=fun _ => exp (B^2)) (fun _ _ => abs_nonneg _)
      (fun _ _ => h.kernel_bound _ _ _)).trans
    rw [prod_const,card_univ]
  rw [abs_zero]
  positivity

theorem Accuracy.bessel (h : Accuracy μ ν X B)
    (hk : (Fintype.card κ : ℝ) ≤ 2*B^16)
    (hc : Close μ ν X ⌊B^17⌋₊ (exp (-(B^19))))
    (hm : mass ν a ≤ exp (B^2)) (ha : ∀ x ∈ ν.atoms, 0 ≤ a x ∧ a x ≤ C)
    (hH : legal s H) (hu : Unique H) (w : κ → β × α) (z : β → α) :
    sectionSum μ (array μ ν X a H) univ w ≤ C*mass ν a + exp (-(B^19)/2) := by
  have he : mass ν (fun x => |a x|) ≤ exp (B^2) :=
    (mass_le ν (fun x hx => (abs_of_nonneg (ha x hx).1).le)).trans hm
  have ht : Close μ ν X (2*Fintype.card κ) (exp (-(B^19))) :=
    fun s hs => hc s (hs.trans (high_size h.large hk))
  exact (Tensor.bessel h.full hH hu ht (h.slots he H) ha w z).trans
    (add_le_add le_rfl (high_error h.large hk (Nat.cast_nonneg _) h.label))

end DF.Tensor
end FourTerm
