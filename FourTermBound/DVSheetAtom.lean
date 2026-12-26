module

public import FourTermBound.DVSheetMove

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
namespace Sheet
open DQ.Random
variable {q n l a t : ℕ}

def cost (t : ℕ) : ℝ := 12*(t:ℝ)/(t:ℝ)^900

variable [NeZero q]

/-- A uniform deck entry, or an integer sheet entry with center
zero and the DN lower bound on its width in integer units. -/
def Single (q t : ℕ) [NeZero q] (D : (ZMod q → ℝ) → ℝ) :=
  D = avg univ ∨
    ∃ (h : ℝ) (hp : 0 < h), (t:ℝ)^900 ≤ h ∧
      ∀ f : ZMod q → ℝ, D f = (Bump.law hp).apply (fun z => f z)

theorem Single.variation {D : (ZMod q → ℝ) → ℝ} (d : Single q t D)
    (hq : q ≤ t) (g : ZMod q → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (v : ZMod q) :
    D (fun x => g (x+v)) ≤ D g + cost t := by
  rcases d with rfl | ⟨h,hp,hs,hd⟩
  · rw [Rule.shift]
    exact le_add_of_nonneg_right (by unfold cost;positivity)
  have ht : 0 < t := (NeZero.pos q).trans_le hq
  have he : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hv : |((v.val:ℤ):ℝ)| ≤ (t:ℝ) := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr ((ZMod.val_lt v).le.trans hq)
  have hd' := Bump.variation ((one_le_pow₀ he).trans hs) (v.val:ℤ)
    (g:=fun z => g z) (fun _ => hg _) hp
  simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] at hd'
  rw [hd,hd]
  apply hd'.trans
  apply add_le_add le_rfl
  rw [cost]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)
  rw [Int.cast_natCast] at hv
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hp.le

end Sheet
end DN
end FourTerm
