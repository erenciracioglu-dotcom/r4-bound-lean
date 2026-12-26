module

public import FourTermBound.DVProgRecovery
public import FourTermBound.DVDGGlobal
public import FourTermBound.DVDJInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG
attribute [local irreducible] npowRec

lemma pad_unpad (I : Box) (x : Padded I) : pad I (unpad I x) = x := by
  ext i
  have h : ((4*(I.H i:ℤ):ℤ) : ZMod (4*I.H i)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_mul,Nat.cast_ofNat,dvd_refl]
  rw [pad_apply,unpad,Int.emod_def,Int.cast_sub,Int.cast_sub,Int.cast_mul,h,zero_mul,
    sub_zero,Int.cast_add,add_sub_cancel_right,Int.cast_natCast,ZMod.natCast_zmod_val]

/-- The remaining DA inverse assertion on a product of padded cyclic groups. -/
def Progressions (D : ℕ) : Prop :=
  ∀ (I : Box) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b → 0 < I.n → (I.n:ℝ) ≤ b →
    I.Long (b^200000) → ∀ W : Padded I → ℝ, (∀ x, |W x| ≤ 1) →
      exp (-(b^40)) < (pairing I).cube (onGroup W) → Progression.Found I b W

theorem Progressions.inverse {D : ℕ} (h : Progressions D) : Inverse D := by
  intro I b hb hd hn hi hl W hw hc
  obtain ⟨m,F,g,hF,hg⟩ := (h I b hb hd hn hi hl W hw hc).recover hw (pad_unpad I)
  refine ⟨⟨m,F,g⟩,hF.increase (Progression.fits hb),?_⟩
  apply le_trans _ hg
  exact exp_monotone (neg_le_neg (pow_le_pow_right₀ (by linarith only [hb]) (by decide)))

end DG
end FourTerm
