module

public import FourTermBound.DVDFCylinder
public import FourTermBound.DVDFSignedLevel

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

variable [Fintype β]

/-- Physical hypotheses for the projection estimate at one level. -/
structure Conditions (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (q k : ℕ) (R C ε : ℝ) : Prop where
  full : ∀ i, Full (μ i)
  size : 1 ≤ C
  cap : ∀ i x y, |kernel (μ i) x y| ≤ C
  count : 0 < q
  even : Even q
  scale : 3 ≤ R
  room : 12 * ((q*k:ℕ):ℝ) ≤ R^2
  close : Close μ ν X (q*k) ε
  error : ∀ d ≤ k, ((Fintype.card β:ℝ)^(q*d))*(ε*(C^d)^q) ≤ 1

def Bounded (ν : Measure Ω) (a : Ω → ℝ) (C : ℝ) (k q : ℕ) :=
  ∀ x ∈ ν.atoms, |a x| * C^k ≤ 4^q

variable (h : Conditions μ ν X q k R C ε)
include h

lemma Conditions.weaken {d : ℕ} (hd : d ≤ k) :
    Conditions μ ν X q d R C ε := by
  have ht : q*d ≤ q*k := Nat.mul_le_mul_left _ hd
  refine ⟨h.full,h.size,h.cap,h.count,h.even,h.scale,?_,
    fun s hs => h.close s (hs.trans ht),fun e he => h.error e (he.trans hd)⟩
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num)) h.room

lemma Conditions.normal : Normal μ := fun i => (h.full i).unit

lemma Conditions.bound (ha : Bounded ν a C k q) (x) (hx : x ∈ ν.atoms) : |a x| ≤ 4^q :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h.size)).trans (ha x hx)

lemma Conditions.frozen (ha : Bounded ν a C k q) (hk : 0 < k) (i : β) (b : α) :
    Bounded ν (freeze μ X a i b) C (k-1) q := by
  have hp : 0 ≤ C := zero_le_one.trans h.size
  intro x hx
  rw [freeze,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num)]
  calc
    _ ≤ |a x| * C * C^(k-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_self (by positivity) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (h.cap i _ _) (abs_nonneg _))
    _ = |a x| * C^k := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hk]
    _ ≤ _ := ha x hx

variable [Fintype κ]

lemma Conditions.slots (he : k = Fintype.card κ) (ha : mass ν (fun x => |a x|) ≤ 1)
    (H : (κ → β) → Prop) : Slots (array μ ν X a H) (C^k) := by
  have hp : 0 ≤ C := zero_le_one.trans h.size
  intro v w
  rw [entry,array_read]
  split
  · apply (abs_mass _ _).trans
    apply le_trans _ (show mass ν (fun x => C^k* |a x|) ≤ C^k by
      rw [weight_move]; exact mul_le_of_le_one_right (by positivity) ha)
    apply mass_le
    intro x _
    rw [abs_mul,mul_comm,feature,abs_prod]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (prod_le_prod₀ (g:=fun _ => C) (fun _ _ => abs_nonneg _)
      (fun _ _ => h.cap _ _ _)).trans
    rw [prod_const,card_univ,he]
  rw [abs_zero]
  positivity

end DF.Tensor
end FourTerm
