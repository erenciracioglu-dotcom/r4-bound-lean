module

public import FourTermBound.DVTestSelection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

variable (hR : 100 ≤ R)

def integers (R : ℝ) : Finset ℤ := Icc (-(⌈exp R⌉₊:ℤ)) (⌈exp R⌉₊:ℤ)
def tensors (d k : ℕ) (R : ℝ) : Finset (Fin k → Fin d → Fin d → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ => integers R

lemma tensor_mem (hg : Eligible G R) : G.Ω ∈ tensors d k R := by
  simp only [tensors,Fintype.mem_piFinset,integers,mem_Icc]
  intro i j l
  have hu := abs_le.mp ((hg.hc i j l).trans (Nat.le_ceil (exp R)))
  exact_mod_cast hu

include hR in
lemma card_integers : ((integers R).card:ℝ) ≤ exp (2*R) := by
  have hl : 5 ≤ exp R := by linarith only [hR,add_one_le_exp R]
  rw [integers,Int.card_Icc,show 2*R = R+R by ring, exp_add]
  generalize he : ⌈exp R⌉₊ = m
  have hu := Nat.ceil_lt_add_one (exp_pos R).le
  rw [he] at hu
  have hm : ((m:ℤ)+1- -m).toNat = m+1+m := by omega
  rw [hm]
  push_cast
  nlinarith only [hu,hl]

lemma inject : Function.Injective (Law.Ω (d:=d) (k:=k)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  cases h
  rfl

def laws (d k : ℕ) (R : ℝ) : Finset (Law d k) :=
  (tensors d k R).preimage Law.Ω inject.injOn

lemma law_mem (hg : Eligible G R) : G ∈ laws d k R := mem_preimage.mpr (tensor_mem hg)

include hR in
lemma card_laws (hd : (d:ℝ) ≤ R) (hk : (k:ℝ) ≤ R) :
    ((laws d k R).card:ℝ) ≤ exp (R^5) := by
  have he : (laws d k R).card ≤ (tensors d k R).card :=
    card_le_card_of_injOn Law.Ω (fun _ ha => mem_preimage.mp ha) inject.injOn
  apply (Nat.cast_le.mpr he).trans
  simp only [tensors,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (card_integers hR) d) d) k).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  have h : 0 ≤ R := by linarith only [hR]
  apply (mul_le_mul hk (mul_le_mul hd (mul_le_mul hd (le_refl (2*R)) (by positivity)
    h) (by positivity) h) (by positivity) h).trans
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith only [hR]) (show 0 ≤ R^4 by positivity)]

end DI.Cover
end FourTerm
