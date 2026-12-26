module

public import FourTermBound.DVPairedLoad
public import FourTermBound.DVRotation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {θ τ w r A B : ℝ} {X Y : ℕ}

def invAmp (Y : ℕ) (θ τ : ℝ) (x : ℤ) : ℝ := (amp Y (x*θ+τ))⁻¹

lemma positive (Y : ℕ) (θ τ : ℝ) (x : ℤ) : 0 < invAmp Y θ τ x :=
  inv_pos.mpr (Pack.pos _ _)

lemma nat_sum (f : ℤ → ℝ) (X : ℕ) : (∑ i ∈ Ico (0:ℤ) (X:ℤ), f i) =
    ∑ i ∈ range X, f i := by
  apply sum_bij' (fun i _ => i.toNat) (fun (i : ℕ) _ => (i:ℤ))
  · intro i hi
    rw [mem_range]
    rw [mem_Ico] at hi
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i hi
    exact Int.toNat_of_nonneg (mem_Ico.mp hi).1
  · intro i _
    simp
  · intro i hi
    rw [Int.toNat_of_nonneg (mem_Ico.mp hi).1]

theorem pick_side (I : Box) (V : Fin I.n → ℕ) (t : Vec I.n) {W : Finset (Pt I.n)}
    (hW : W ⊆ I.sites) (hs : (I.sites.card:ℝ) ≤ exp A * W.card)
    (h : ∀ x ∈ W, (∏ j, amp (V j) (x j*θ + t j)) ≤ exp B) (hw : A+B < I.n*w) :
    ∃ j, exp (-w) ≤ avg (range (I.H j)) (fun i => invAmp (V j) θ (t j) i) := by
  let f (j : Fin I.n) := invAmp (V j) θ (t j)
  let g (x : Pt I.n) := ∏ j, f j (x j)
  have he (x : Pt I.n) (hx : x ∈ W) : exp (-B) ≤ g x := by
    unfold g f invAmp
    rw [prod_inv_distrib,exp_neg]
    exact (inv_anti₀ (prod_pos fun _ _ => Pack.pos _ _)) (h x hx)
  have hl := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg hW
    (fun _ _ _ => prod_nonneg fun _ _ => (positive _ _ _ _).le))
  rw [sum_const,nsmul_eq_mul] at hl
  by_contra! hn
  have hu (j : Fin I.n) : (∑ i ∈ Ico (0:ℤ) (I.H j:ℤ), f j i) ≤ exp (-w)*I.H j := by
    rw [nat_sum]
    have h₀ := hn j
    rw [avg,card_range,div_lt_iff₀ (by exact_mod_cast I.pos j)] at h₀
    exact h₀.le
  have h₁ := prod_mono univ _ _
    (fun j => sum_nonneg fun _ _ => (positive (V j) θ (t j) _).le) hu
  rw [prod_univ_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,
    ← Nat.cast_prod,← I.card] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left (hl.trans h₁) (exp_pos A).le)
  rw [← mul_assoc,← mul_assoc,← exp_add] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right hs (exp_pos (-B)).le).trans h₂
  rw [mul_comm (I.sites.card:ℝ)] at h₃
  have h₄ := le_of_mul_le_mul_right h₃ I.real_card
  rw [exp_le_exp] at h₄
  linarith only [hw,h₄]

lemma pick_pair {i : Fin a} {W : Finset (Pt l)} (hW : W ⊆ (R.xBox U i).sites)
    (hs : (((R.xBox U i).sites.card):ℝ) ≤ exp A * W.card)
    {t : Vec l} (h : ∀ s ∈ W, pairedLoad R U i θ t s ≤ exp B) (hw : A+B < l*w) :
    ∃ j, exp (-w) ≤ avg (range (U.len (R.x i j)))
      (fun x => invAmp (U.len (R.y i j)) θ (t j) x) :=
  pick_side (R.xBox U i) (fun j => U.len (R.y i j)) t hW hs h hw

end DJ
end FourTerm
