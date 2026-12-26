module

public import FourTermBound.DVDCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

variable {W : α → ℝ} {R η ρ : ℝ} {P Q : α → Prop}

def bad (P : α → Prop) (x : α) : ℝ := if P x then 0 else 1

def Most (ρ : ℝ) (P : α → Prop) := av (bad P) ≤ ρ

lemma Most.weaken (h : Most ρ P) (he : ∀ x, P x → Q x) : Most ρ Q := by
  apply le_trans (av_mono (f:=bad Q) (g:=bad P) ?_) h
  intro x
  by_cases hp : P x
  · simp [bad,hp,he x hp]
  by_cases hq : Q x <;> simp [bad,hp,hq]

lemma Most.bound [Nonempty α] (h : Most ρ P) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hg : ∀ x, P x → f x ≤ b) (hf : ∀ x, f x ≤ R) :
    av f ≤ b + ρ*R := by
  have hh (x) : f x ≤ b + bad P x * R := by
    by_cases hx : P x
    · simpa only [bad,hx,ite_true,zero_mul,add_zero] using hg x hx
    simp only [bad,hx,ite_false,one_mul]
    exact (hf x).trans (le_add_of_nonneg_left hb)
  apply (av_mono hh).trans
  rw [av_add,av_const,av_right]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h hR) _

lemma absorb (hq : 0 < q) (hb : 1 ≤ b) (he : 0 ≤ η) :
    b^q + η ≤ (b+η)^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hx := pow_le_pow_left₀ (zero_le_one.trans hb) (le_add_of_nonneg_right he) k
  rw [pow_succ,pow_succ, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (zero_le_one.trans hb))
    (le_mul_of_one_le_left he (one_le_pow₀ (hb.trans (le_add_of_nonneg_right he))))

lemma av_raise [Nonempty α] (hq : 0 < q) (hR : 1 ≤ R) (he : 0 ≤ η) (hv : 0 ≤ v)
    (hr : ρ*R^q ≤ η) (hh : Most ρ P) (hf : ∀ x, 0 ≤ f x)
    (ha : ∀ x, f x ≤ R*v) (ht : ∀ x, P x → f x ≤ (1+η)*v) :
    av (fun x => f x^q) ≤ (1+2*η)^q*v^q := by
  have hp : 0 ≤ R := zero_le_one.trans hR
  have hu := hh.bound (f:=fun x => f x^q)
    (show 0 ≤ ((1+η)*v)^q by positivity) (show 0 ≤ (R*v)^q by positivity)
    (fun x hx => pow_le_pow_left₀ (hf _) (ht x hx) _) (fun x => pow_le_pow_left₀ (hf _) (ha x) _)
  apply hu.trans
  rw [mul_pow,mul_pow,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv _)
  exact (add_le_add_right hr _).trans ((absorb hq (le_add_of_nonneg_right he) he).trans_eq
    (by ring_nf))

end DC
end FourTerm
