module

public import FourTermBound.DVShifts
public import FourTermBound.DVTent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Box
variable {I J : Box} {ε : ℝ}

def trimming (H : ℕ) (ε : ℝ) := ⌊ε * H⌋₊

def interior (I : Box) (ε : ℝ) : Finset (Pt I.n) :=
  Fintype.piFinset fun i =>
    Ico (trimming (I.H i) ε : ℤ) ((I.H i:ℤ) - trimming (I.H i) ε)

lemma small_int {H : ℕ} {z : ℤ} (h : |(z:ℝ)| ≤ ε*H) :
    |z| ≤ (trimming H ε:ℤ) := by
  have hh : (z.natAbs:ℝ) ≤ ε*H := by simpa using h
  have h' : z.natAbs ≤ trimming H ε := Nat.le_floor hh
  rw [abs_le]
  omega

lemma translated {x y : Pt I.n} (hx : x ∈ I.interior ε)
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) : x+y ∈ I.sites := by
  rw [I.mem]
  intro i
  rw [interior,Fintype.mem_piFinset] at hx
  have h₁ := mem_Ico.mp (hx i)
  have h₂ := abs_le.mp (small_int (hy i))
  rw [Pi.add_apply]
  omega

lemma inside_size (H : ℕ) (he : 0 ≤ ε) :
    (1-2*ε)*H ≤ ((Ico (trimming H ε:ℤ) ((H:ℤ)-trimming H ε)).card:ℝ) := by
  rw [Int.card_Ico]
  have hh : (trimming H ε:ℝ) ≤ ε*H := Nat.floor_le (by positivity)
  have h₀ : (H:ℝ) - trimming H ε - trimming H ε ≤
      (((H:ℤ)-trimming H ε-trimming H ε).toNat:ℝ) := by
    exact_mod_cast Int.self_le_toNat ((H:ℤ)-trimming H ε-trimming H ε)
  linarith only [hh,h₀]

theorem interior_size (I : Box) (he : 0 ≤ ε) (he' : ε ≤ 1/10) :
    (1-2*ε*I.n)*I.sites.card ≤ ((I.interior ε).card:ℝ) := by
  have hu : 0 ≤ 1-2*ε := by linarith only [he']
  have h : 1-2*ε*I.n ≤ (1-2*ε)^I.n := by
    rw [sub_eq_add_neg 1 (2*ε),mul_comm (2*ε),sub_eq_add_neg,← mul_neg]
    exact one_add_mul_le_pow (by linarith only [he']) _
  apply le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  rw [interior,Fintype.card_piFinset,Nat.cast_prod,I.card,Nat.cast_prod]
  have g := Smoothing.prod_mono univ (fun i => (1-2*ε)*(I.H i:ℝ)) _
    (fun i => mul_nonneg hu (Nat.cast_nonneg _)) (fun i => inside_size (I.H i) he)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using g

theorem omitted (he : 0 ≤ ε) (he' : ε ≤ 1/10) {y : Pt I.n}
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) :
    (((I.sites \ (I.interior ε).image fun x => x+y).card):ℝ) ≤ 2*ε*I.n*I.sites.card := by
  have hi : Function.Injective (fun x : Pt I.n => x+y) := fun _ _ => add_right_cancel
  have sub : (I.interior ε).image (fun x => x+y) ⊆ I.sites := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact translated hx hy
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_image_of_injective _ hi]
  linarith only [I.interior_size he he']

theorem interior_shift_sum (he : 0 ≤ ε) (he' : ε ≤ 1/10) {y : Pt I.n}
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) (f : Pt I.n → ℝ) {M : ℝ}
    (hm : 0 ≤ M) (hf : ∀ x ∈ I.sites, f x ≤ M) :
    (∑ x ∈ I.sites, f x) - 2*ε*I.n*I.sites.card*M ≤
      ∑ x ∈ I.interior ε, f (x+y) := by
  have hi : Function.Injective (fun x : Pt I.n => x+y) := fun _ _ => add_right_cancel
  let S := (I.interior ε).image (fun x => x+y)
  have sub : S ⊆ I.sites := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact translated hx hy
  have h₁ : ∑ x ∈ I.sites \ S, f x ≤ 2*ε*I.n*I.sites.card*M := by
    apply le_trans (sum_le_sum (fun x hx => hf x (mem_sdiff.mp hx).1))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (omitted he he' hy) hm
  have h₂ := sum_sdiff (f:=f) sub
  rw [← sum_image hi.injOn]
  exact sub_le_iff_le_add.mpr (h₂.symm.trans_le (by rw [add_comm]; exact add_le_add le_rfl h₁))

end Box
end FourTerm
