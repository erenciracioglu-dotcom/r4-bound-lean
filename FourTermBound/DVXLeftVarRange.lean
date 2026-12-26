module

public import FourTermBound.DVXLeftOrbit
public import FourTermBound.DVRowCost
public import FourTermBound.DVInsertionCost
public import FourTermBound.DVProductGrowth

@[expose] public section

/-!
# The range of the stacked inserted map at the bounded part of the left variable

Written by Claude (step C7 for `SampleContacts`, part C7b, the bounds). The
third part of the left factor of a window is the stacked inserted map at
`inverse S (errVec ...) + c` (`leftOrbit_at`). Here this vector is bounded:
the slow errors of the phases by `Phase.error_le`, the fractional part of
the frozen terms by `fracPart_bound`, the inverse of the pivot frame by
`inv_bound`, and `c` by one. An inserted map of a given size then sends it
into a range (`insert_range`).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

variable {m' d k M : ℕ}

/-- Twice an exponential is at most the exponential one higher. -/
lemma two_exp_le (x : ℝ) : 2 * exp x ≤ exp (x + 1) := by
  rw [exp_add x 1]
  have h := mul_le_mul_of_nonneg_left
    (show (2:ℝ) ≤ exp 1 by linarith only [add_one_le_exp (1:ℝ)]) (exp_pos x).le
  linarith only [h]

/-- An inserted map of size `Bd` sends a vector bounded by `exp r` into the
range `Bd + r`. -/
theorem insert_range {F : Test d k} {H₀ : AddSubgroup (Vec k)}
    (A : Signal.Insertion F.G H₀ M) {Bd r : ℝ} (hs : A.Size Bd) {u : Vec M}
    (hu : Bounded u (exp r)) : Phase.InRange (A.J u) (Bd + r) := by
  have h := hs u (exp r) (exp_pos r).le hu
  rw [← exp_add] at h
  exact h

/-- The bounded part of the left variable of a window, at a point of the
box of the kept variables and any frozen variables `z`. -/
theorem left_var_bound {J : Box} {Ls : ℝ} {g₀ : Fin M → Pt J.n → ℝ}
    (R : ∀ j, Phase.Parts J Ls (g₀ j)) (S : DK.Frame M) (α : Fin M → ℝ)
    (β : Fin M → Fin m' → ℝ) (c : Vec M) {v : Pt J.n} (hv : v ∈ J.sites) (z : Pt m')
    {Lz Bs : ℝ} (hLs : 0 ≤ Ls) (hn : (J.n:ℝ) ≤ Ls)
    (hz : 1 + ∑ t, |(z t : ℝ)| ≤ exp Lz) (hm : (M:ℝ) ≤ Bs) (hg : S.good Bs)
    (hBs : 0 ≤ Bs) (hc : Bounded c 1) :
    Bounded (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c)
      (exp (Bs + (2*M*Bs + (3*Ls + Lz + 1)) + 1)) := by
  have hs : 0 ≤ ∑ t, |(z t : ℝ)| := Finset.sum_nonneg fun t _ => abs_nonneg _
  have hLz : 0 ≤ Lz := one_le_exp_iff.mp (by linarith only [hz,hs])
  have he : Bounded (errVec R α β (Fin.append v z)) (exp (3*Ls + Lz + 1)) := by
    intro j
    have e1 : errVec R α β (Fin.append v z) j =
        Phase.error R v j + fracPart (α j) (β j) z := by
      unfold errVec
      rw [keptPart_append,frozenPart_append]
    rw [e1]
    have h1 := Phase.error_le R hv j
    have h2 := fracPart_bound (α j) (β j) z
    have h3 : (J.n:ℝ) * exp (2*Ls) ≤ exp (3*Ls) := by
      rw [show 3*Ls = Ls + 2*Ls by ring,exp_add]
      exact mul_le_mul_of_nonneg_right (hn.trans (by linarith only [add_one_le_exp Ls]))
        (exp_pos _).le
    have h4 : exp (3*Ls) ≤ exp (3*Ls + Lz) := exp_le_exp.mpr (by linarith only [hLz])
    have h5 : exp Lz ≤ exp (3*Ls + Lz) := exp_le_exp.mpr (by linarith only [hLs])
    have h6 := two_exp_le (3*Ls + Lz)
    apply (abs_add_le _ _).trans
    linarith only [h1,h2,h3,h4,h5,h6,hz]
  have hi := Signal.Selection.inv_bound hm hg he
  have hX : 0 ≤ Bs + (2*M*Bs + (3*Ls + Lz + 1)) := by
    have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg M)) hBs
    linarith only [h,hBs,hLs,hLz]
  have h1 : 1 ≤ exp (Bs + (2*M*Bs + (3*Ls + Lz + 1))) := one_le_exp_iff.mpr hX
  have h7 := two_exp_le (Bs + (2*M*Bs + (3*Ls + Lz + 1)))
  intro j
  show |Signal.Selection.inverse S (errVec R α β (Fin.append v z)) j + c j| ≤ _
  apply (abs_add_le _ _).trans
  linarith only [hi j,hc j,h1,h7]

end DX
end FourTerm
