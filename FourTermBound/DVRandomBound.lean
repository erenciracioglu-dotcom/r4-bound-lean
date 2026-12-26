module

public import FourTermBound.DVRandomClose
public import FourTermBound.DVRandomTail

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

variable {p z t : ℕ}

lemma error_cost (hq : 2 ≤ q) (hl : q ≤ z) (hz : exp ((p:ℝ)^2) ≤ z)
    (ht : z^8 ≤ t) : 1/(t:ℝ) ≤ price p q := by
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hw : (q:ℝ) ≤ z := by exact_mod_cast hl
  have hb : 2 ≤ (z:ℝ) := hq'.trans hw
  have h₁ : exp ((p:ℝ)^2)*4*(q:ℝ)^2 ≤ (t:ℝ) := by
    have h₀ : (4:ℝ) ≤ (z:ℝ)^2 := by nlinarith only [hb]
    apply (mul_le_mul (mul_le_mul hz h₀ (by norm_num) (by positivity))
      (pow_le_pow_left₀ (by positivity) hw 2) (by positivity) (by positivity)).trans
    rw [show (z:ℝ)*(z:ℝ)^2*(z:ℝ)^2 = (z:ℝ)^5 by ring]
    exact (pow_le_pow_right₀ (by linarith only [hb]) (by decide : 5 ≤ 8)).trans
      (by exact_mod_cast ht)
  have hq0 : 0 < (q:ℝ) := by linarith only [hq']
  have ht0 : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) h₁
  rw [price,exp_neg]
  field_simp
  linarith only [h₁]

variable {α : Type} {Q : Rule α} {s j d k : ℕ} (D : α → System n s j a d k)

/-- DN's one-prime comparison is required only separately for
the spatial and mixed rectangular blocks. -/
def Marginals (Q : Rule α) (row : ∀ i, Fin r → Fin (D i).m)
    (col : ∀ i, Fin l → Fin (D i).m) (z t : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], q ≤ z →
    Close Q (fun i => linear (D i) q (col i)) (1/(t:ℝ)) ∧
    Close Q (fun i => mixed (D i) q (row i) (col i)) (1/(t:ℝ))

theorem rank_loss (row : ∀ i, Fin r → Fin (D i).m)
    (col : ∀ i, Fin l → Fin (D i).m)
    (h₁ : n+2*p^2+4 ≤ l) (h₂ : a+r+2*p^2+4 ≤ l) (hz : 2 ≤ z)
    (hl : exp ((p:ℝ)^2) ≤ z) (ht : z^8 ≤ t)
    (hf : ∀ i q, Nat.Prime q → q ∣ (D i).M → q ≤ z)
    (h : Marginals D Q row col z t) :
    Q.prob (fun i => ¬ (D i).Good r) ≤ exp (-((p:ℝ)^2)) := by
  apply (Rule.union_bound (s:=primes z) (fun q i => ¬ spans (D i) q r) (by
    intro i _ hi
    by_contra hh
    apply hi
    intro q hq hv
    exact of_not_not fun he => hh ⟨q,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.two_le,hf i q hq hv⟩,hq⟩,he⟩)).trans
  apply le_trans _ (prices p hz)
  apply sum_le_sum
  intro q hq
  obtain ⟨hh,hp⟩ := mem_filter.mp hq
  obtain ⟨htwo,hu⟩ := mem_Icc.mp hh
  let inst : Fact q.Prime := ⟨hp⟩
  obtain ⟨he,hg⟩ := h q hu
  have eh := error_cost htwo hu hl ht
  apply (test_cost (D:=D) row col he hg).trans
  exact add_le_add (add_le_add (power_price htwo h₁) eh)
    (add_le_add (power_price htwo h₂) eh)

end Random
end DQ
end FourTerm
