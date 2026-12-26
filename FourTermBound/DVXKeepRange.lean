module

public import FourTermBound.DVXCloseRow
public import FourTermBound.DVXPathFreeze

@[expose] public section

/-!
# The shifts of the path of a sample along the kept variables

Written by Claude (step C4 for `SampleContacts`). The bound that
`DH.Table.cheap_range` asks of a path, for the path of a sample of a chart
along the kept variables and the ranges of `DX.law_approximates`: on a box
whose edges are at most the sides of the kept variables, every shift of the
path is at most a constant times `W.step * U l * N`, where `U l` is the
range of the entries of the second seed in the column of the kept variable
`j₀`, as soon as `N` is at least `exp (-lam)` times the side of `j₀` and
the width of the second seed in that column is at least `exp (-ν)`.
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
open DN DN.Groups DI.Sample

variable {m m' : ℕ}
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- The range of an entry of the second seed in a column is at least two,
and so its integer part is at least half of it. -/
lemma range_floor (call : Call p C δ w t I f U) (l : Fin I.n) (t₀ : Fin A.total) :
    A.half false (some t₀) / A.pitch l (some t₀) / 2 ≤
      (⌊A.half false (some t₀) / A.pitch l (some t₀)⌋₊ : ℝ) := by
  have h1 := A.scale_min call false l (some t₀)
  have h2 := raw_size call l
  have h3 : (1:ℝ) ≤ P p^12 := one_le_pow₀ (by linarith only [call.high_P])
  have h4 := add_one_le_exp (P p^12)
  have h5 := Nat.lt_floor_add_one (A.half false (some t₀) / A.pitch l (some t₀))
  linarith only [h1,h2,h3,h4,h5]

/-- Every shift of the path of a sample along the kept variables is at most
`2 * m * exp (lam + ν)` times `W.step * U l * N`. -/
lemma keep_range (call : Call p C δ w t I f U) (R : Spatial A)
    (σ : Fin (m + m') ≃ Fin A.total) (W : Progressions m) (w₀ : Pt m')
    (Hs : Fin m → ℕ) (hs : ∀ j, 0 < Hs j) (j₀ : Fin m) {N : ℕ} {lam ν : ℝ}
    (hJ : ∀ j, (Hs j : ℝ) ≤ A.sides (σ (Fin.castAdd m' j)))
    (hN : exp (-lam) * (A.sides (σ (Fin.castAdd m' j₀)) : ℝ) ≤ N)
    (hν : exp (-ν) ≤ A.half false (some (σ (Fin.castAdd m' j₀))))
    (y : Pt m) (hy : y ∈ (⟨m,Hs,hs⟩ : Box).sites) (l : Fin I.n) :
    |(motion (keepPath ((siteOf R).perm σ) W w₀).1 y l : ℝ)| ≤
      (2 * m * exp (lam + ν)) *
        (((W.step * ⌊A.half false (some (σ (Fin.castAdd m' j₀))) /
          A.pitch l (some (σ (Fin.castAdd m' j₀)))⌋₊ : ℕ) : ℝ) * N) := by
  have hH : (0:ℝ) < I.H l := by exact_mod_cast I.pos l
  have hS₀ : (0:ℝ) < A.sides (σ (Fin.castAdd m' j₀)) := by
    exact_mod_cast A.side_pos (σ (Fin.castAdd m' j₀))
  have hleft : |(motion (keepPath ((siteOf R).perm σ) W w₀).1 y l : ℝ)| ≤
      (W.step:ℝ) * ((m:ℝ) * I.H l) := by
    change |((∑ j, y j * ((W.step:ℤ) * R.col l (σ (Fin.castAdd m' j))) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    have he (j : Fin m) :
        |((y j * ((W.step:ℤ) * R.col l (σ (Fin.castAdd m' j))) : ℤ) : ℝ)| ≤
          (W.step:ℝ) * (I.H l:ℝ) := by
      have hS : (0:ℝ) < A.sides (σ (Fin.castAdd m' j)) := by
        exact_mod_cast A.side_pos (σ (Fin.castAdd m' j))
      have hyj : |(y j : ℝ)| ≤ Hs j := by
        obtain ⟨h₁,h₂⟩ := ((⟨m,Hs,hs⟩ : Box).mem _).mp hy j
        rw [← Int.cast_abs,abs_of_nonneg h₁]
        exact_mod_cast h₂.le
      have hsl := slope_le_one R l (σ (Fin.castAdd m' j))
      have e : R.slope l (σ (Fin.castAdd m' j)) =
          (A.sides (σ (Fin.castAdd m' j)) : ℝ)/I.H l *
            (R.col l (σ (Fin.castAdd m' j)) : ℝ) := rfl
      rw [e,abs_mul,abs_of_pos (div_pos hS hH),div_mul_eq_mul_div,div_le_iff₀ hH,
        one_mul] at hsl
      rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,abs_mul,abs_mul,Nat.abs_cast]
      calc |(y j:ℝ)| * ((W.step:ℝ) * |(R.col l (σ (Fin.castAdd m' j)) : ℝ)|)
          ≤ (A.sides (σ (Fin.castAdd m' j)) : ℝ) *
              ((W.step:ℝ) * |(R.col l (σ (Fin.castAdd m' j)) : ℝ)|) :=
            mul_le_mul_of_nonneg_right (hyj.trans (hJ j))
              (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
        _ = (W.step:ℝ) * ((A.sides (σ (Fin.castAdd m' j)) : ℝ) *
              |(R.col l (σ (Fin.castAdd m' j)) : ℝ)|) := by ring
        _ ≤ (W.step:ℝ) * (I.H l:ℝ) := mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg _)
    apply (sum_le_sum (s:=univ) (fun j _ => he j)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)
  have hfl := range_floor (A:=A) call l (σ (Fin.castAdd m' j₀))
  have ex : A.half false (some (σ (Fin.castAdd m' j₀))) /
      A.pitch l (some (σ (Fin.castAdd m' j₀))) *
        (A.sides (σ (Fin.castAdd m' j₀)) : ℝ) =
      A.half false (some (σ (Fin.castAdd m' j₀))) * I.H l := by
    show A.half false (some (σ (Fin.castAdd m' j₀))) /
      ((A.sides (σ (Fin.castAdd m' j₀)) : ℝ)/I.H l) *
        (A.sides (σ (Fin.castAdd m' j₀)) : ℝ) = _
    rw [div_div_eq_mul_div,div_mul_cancel₀ _ hS₀.ne']
  have h3 : exp (-ν) * (I.H l:ℝ) ≤
      A.half false (some (σ (Fin.castAdd m' j₀))) /
        A.pitch l (some (σ (Fin.castAdd m' j₀))) *
          (A.sides (σ (Fin.castAdd m' j₀)) : ℝ) := by
    rw [ex]
    exact mul_le_mul_of_nonneg_right hν hH.le
  have hx0 : 0 ≤ A.half false (some (σ (Fin.castAdd m' j₀))) /
      A.pitch l (some (σ (Fin.castAdd m' j₀))) :=
    div_nonneg ((exp_pos _).le.trans hν) (A.pitch_pos l _).le
  have h4 := mul_le_mul_of_nonneg_left hN hx0
  have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (-lam)).le
  have hxN : exp (-lam) * exp (-ν) * (I.H l:ℝ) ≤
      A.half false (some (σ (Fin.castAdd m' j₀))) /
        A.pitch l (some (σ (Fin.castAdd m' j₀))) * N := by
    linarith only [h4,h5]
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h6 : exp (lam+ν) * (exp (-lam) * exp (-ν)) = 1 := by
    rw [← exp_add,← exp_add]
    have e0 : lam+ν+(-lam+-ν) = 0 := by ring
    rw [e0,exp_zero]
  have k0 : 0 ≤ (m:ℝ) * (W.step:ℝ) * exp (lam+ν) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le
  have e7 : ((m:ℝ) * (W.step:ℝ) * exp (lam+ν)) * (exp (-lam) * exp (-ν) * (I.H l:ℝ)) =
      ((m:ℝ) * (W.step:ℝ) * (I.H l:ℝ)) * (exp (lam+ν) * (exp (-lam) * exp (-ν))) := by
    ring
  have h8 : A.half false (some (σ (Fin.castAdd m' j₀))) /
        A.pitch l (some (σ (Fin.castAdd m' j₀))) * N ≤
      2 * (⌊A.half false (some (σ (Fin.castAdd m' j₀))) /
        A.pitch l (some (σ (Fin.castAdd m' j₀)))⌋₊ : ℝ) * N :=
    mul_le_mul_of_nonneg_right (by linarith only [hfl]) hN0
  apply hleft.trans
  calc (W.step:ℝ) * ((m:ℝ) * I.H l)
      = ((m:ℝ) * (W.step:ℝ) * exp (lam+ν)) * (exp (-lam) * exp (-ν) * (I.H l:ℝ)) := by
        rw [e7,h6,mul_one]
        ring
    _ ≤ ((m:ℝ) * (W.step:ℝ) * exp (lam+ν)) *
        (A.half false (some (σ (Fin.castAdd m' j₀))) /
          A.pitch l (some (σ (Fin.castAdd m' j₀))) * N) :=
        mul_le_mul_of_nonneg_left hxN k0
    _ ≤ ((m:ℝ) * (W.step:ℝ) * exp (lam+ν)) *
        (2 * (⌊A.half false (some (σ (Fin.castAdd m' j₀))) /
          A.pitch l (some (σ (Fin.castAdd m' j₀)))⌋₊ : ℝ) * N) :=
        mul_le_mul_of_nonneg_left h8 k0
    _ = (2 * m * exp (lam + ν)) *
        (((W.step * ⌊A.half false (some (σ (Fin.castAdd m' j₀))) /
          A.pitch l (some (σ (Fin.castAdd m' j₀)))⌋₊ : ℕ) : ℝ) * N) := by
        push_cast
        ring

end DX
end FourTerm
