module

public import FourTermBound.DVPairApprox
public import FourTermBound.DVThinLine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

def grid (M : ℕ) := Ico (0:ℤ) (M:ℤ)
def near (M : ℕ) (S A : ℝ) (q : ℕ) (z : ℤ) :=
  (grid M).filter fun x : ℤ => S*|q*((x:ℝ)/M)-z| ≤ A

lemma grid_unit {x : ℤ} (_hM : 0 < M) (hx : x ∈ grid M) :
    |(x:ℝ)/M| ≤ 1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hl) (Nat.cast_nonneg _))]
  exact div_le_one_of_le₀ (by exact_mod_cast hu.le) (Nat.cast_nonneg _)

lemma near_num (hS : 1 ≤ S) (hM : 0 < M) {x : ℤ} {z : ℤ}
    (hx : x ∈ near M S A q z) (hq : (q:ℝ) ≤ A) : z ∈ band ⌊2*A⌋₊ := by
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  have he := (le_mul_of_one_le_left (abs_nonneg _) hS).trans hx
  have hu := abs_sub (q*((x:ℝ)/M)) (q*((x:ℝ)/M)-z)
  rw [sub_sub_cancel,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at hu
  have hz : |(z:ℝ)| ≤ 2*A := hu.trans (by
    linarith only [he,hq,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) q) (grid_unit hM h)])
  have h' : ((↑(|z|.toNat):ℤ):ℝ) ≤ 2*A := by
    rw [Int.toNat_of_nonneg (abs_nonneg _),Int.cast_abs]
    exact hz
  rw [Int.cast_natCast] at h'
  have hr : |z| ≤ (⌊2*A⌋₊:ℤ) := by
    have ht : ((|z|.toNat):ℤ) ≤ (⌊2*A⌋₊:ℤ) := by exact_mod_cast Nat.le_floor h'
    rwa [Int.toNat_of_nonneg (abs_nonneg _)] at ht
  exact mem_Icc.mpr (abs_le.mp hr)

lemma near_small (_hS : 1 ≤ S) (hM : 0 < M) (hD : (M:ℝ) ≤ D*S)
    (hA : 1 ≤ A) (hd : 1 ≤ D) (hq : 0 < q) (z : ℤ) :
    ((near M S A q z).card:ℝ) ≤ 3*D*A := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht : 1 ≤ D*A := one_le_mul_of_one_le_of_one_le hd hA
  have hh (x : ℤ) (hx : x ∈ near M S A q z) : |q*(x:ℝ)-M*z| ≤ D*A := by
    have hb := (mem_filter.mp hx).2
    have hc := mul_le_mul_of_nonneg_right hD (abs_nonneg (q*((x:ℝ)/M)-z))
    rw [mul_assoc] at hc
    have he := hc.trans (mul_le_mul_of_nonneg_left hb (by linarith))
    have hh : q*(x:ℝ)-M*z = (M:ℝ)*(q*((x:ℝ)/M)-z) := by
      rw [mul_sub,mul_left_comm,mul_div_cancel₀ _ hp.ne']
    rw [hh,abs_mul,abs_of_pos hp]
    exact he
  apply (diameter _ (show 0 ≤ 2*(D*A) by linarith only [ht]) ?_).trans (by linarith only [ht])
  intro x hx y hy
  have hu := (abs_sub _ _).trans (add_le_add (hh x hx) (hh y hy))
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hu
  exact ((le_abs_self _).trans ((le_mul_of_one_le_left (abs_nonneg _) hq').trans hu)).trans
    (by linarith)

end Series
end Cubes
end FourTerm
