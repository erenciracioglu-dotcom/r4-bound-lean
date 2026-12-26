module

public import FourTermBound.DVScalarPartner

@[expose] public section

/-!
# Additive and pure quadratic maps beyond the box where they are bounded

Written by Claude (step C4 for `SampleContacts`; DS section 2, "In referring
the formulas back from an affine slice ..."). An additive map that is bounded
on the points of a box is bounded, with the ratio of the sides as loss, on a
larger box; a pure quadratic function likewise with the square of the ratio.
These carry the slow parts of a factor from a piece to the whole progression.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DX
open DH

variable {m d : ℕ}

lemma single_box (N : Fin m → ℕ) (i t : Fin m) :
    0 ≤ (Pi.single i (N i:ℤ) : Pt m) t ∧ (Pi.single i (N i:ℤ) : Pt m) t ≤ N t := by
  by_cases ht : t = i
  · subst ht
    rw [Pi.single_eq_same]
    exact ⟨Int.natCast_nonneg _,le_rfl⟩
  · rw [Pi.single_eq_of_ne ht]
    exact ⟨le_rfl,Int.natCast_nonneg _⟩

lemma pair_box (N : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) (t : Fin m) :
    0 ≤ (Pi.single i (N i:ℤ) + Pi.single j (N j:ℤ) : Pt m) t ∧
      (Pi.single i (N i:ℤ) + Pi.single j (N j:ℤ) : Pt m) t ≤ N t := by
  rw [Pi.add_apply]
  by_cases hti : t = i
  · subst hti
    rw [Pi.single_eq_same,Pi.single_eq_of_ne hij,add_zero]
    exact ⟨Int.natCast_nonneg _,le_rfl⟩
  · rw [Pi.single_eq_of_ne hti,zero_add]
    exact single_box N j t

lemma single_smul (j : Fin m) (a : ℤ) : (Pi.single j a : Pt m) = a • axis j := by
  ext t
  simp [axis,Pi.single_apply]

/-- An additive map bounded by `c` on the points `0 ≤ x ≤ N` is bounded by
`m ρ c` on the points with `|y i| ≤ ρ N i`. -/
theorem line_extend (e : Line m d) (N : Fin m → ℕ) {c ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hb : ∀ x : Pt m, (∀ i, 0 ≤ x i ∧ x i ≤ N i) → Bounded (e x) c)
    (y : Pt m) (hy : ∀ i, |(y i:ℝ)| ≤ ρ * N i) : Bounded (e y) (m * ρ * c) := by
  intro t
  have hsplit : e y = ∑ j, (y j) • e (axis j) := by
    have h := congrArg e (split_point y)
    rw [map_sum] at h
    simp only [map_zsmul] at h
    exact h
  rw [hsplit]
  simp only [Finset.sum_apply,zsmul_eq_mul]
  have hj : ∀ j, |(y j:ℝ) * e (axis j) t| ≤ ρ * c := by
    intro j
    have hb1 := hb (Pi.single j (N j:ℤ)) (single_box N j) t
    rw [single_smul,map_zsmul,Pi.smul_apply,zsmul_eq_mul,abs_mul,Int.cast_natCast,
      Nat.abs_cast] at hb1
    rw [abs_mul]
    calc |(y j:ℝ)| * |e (axis j) t| ≤ (ρ * N j) * |e (axis j) t| :=
          mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
      _ = ρ * ((N j:ℝ) * |e (axis j) t|) := by ring
      _ ≤ ρ * c := mul_le_mul_of_nonneg_left hb1 hρ
  calc |∑ j, (y j:ℝ) * e (axis j) t| ≤ ∑ j, |(y j:ℝ) * e (axis j) t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, ρ * c := Finset.sum_le_sum fun j _ => hj j
    _ = m * ρ * c := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

/-- A quadratic function that vanishes at zero and is even is the double sum
of its quadratic coefficients. -/
lemma pure_form {f : Pt m → ℝ} (Q : Quad m) (hQ : ∀ x, Q.eval x = f x)
    (h0 : f 0 = 0) (he : ∀ x, f (-x) = f x) (x : Pt m) :
    f x = ∑ i, ∑ j, Q.q i j * x i * x j := by
  have hc : Q.c = 0 := by
    have h := hQ 0
    simp only [Quad.eval,Pi.zero_apply,Int.cast_zero,mul_zero,Finset.sum_const_zero,
      add_zero] at h
    rw [h,h0]
  have h1 : Q.c + (∑ i, Q.l i * x i) + ∑ i, ∑ j, Q.q i j * x i * x j = f x := hQ x
  have h2 : Q.c + (∑ i, Q.l i * (((-x) i:ℤ):ℝ)) +
      ∑ i, ∑ j, Q.q i j * (((-x) i:ℤ):ℝ) * (((-x) j:ℤ):ℝ) = f x := by
    rw [← he x]
    exact hQ (-x)
  have e1 : (∑ i, Q.l i * (((-x) i:ℤ):ℝ)) = -∑ i, Q.l i * x i := by
    simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  have e2 : (∑ i, ∑ j, Q.q i j * (((-x) i:ℤ):ℝ) * (((-x) j:ℤ):ℝ)) =
      ∑ i, ∑ j, Q.q i j * x i * x j := by
    simp only [Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul,neg_neg]
  rw [e1,e2] at h2
  linarith only [h1,h2,hc]

/-- A pure quadratic function bounded by `c` on the points `0 ≤ x ≤ N` is
bounded by `2 m² ρ² c` on the points with `|y i| ≤ ρ N i`. -/
theorem pure_extend {f : Pt m → ℝ} (hq : Quadratic f) (h0 : f 0 = 0)
    (he : ∀ x, f (-x) = f x) (N : Fin m → ℕ) {c ρ : ℝ}
    (hb : ∀ x : Pt m, (∀ i, 0 ≤ x i ∧ x i ≤ N i) → |f x| ≤ c)
    (y : Pt m) (hy : ∀ i, |(y i:ℝ)| ≤ ρ * N i) :
    |f y| ≤ 2 * (m:ℝ)^2 * ρ^2 * c := by
  obtain ⟨Q,hQ⟩ := hq
  have hform := pure_form Q hQ h0 he
  have hc : 0 ≤ c :=
    (abs_nonneg _).trans (hb 0 (fun i => ⟨le_rfl,Int.natCast_nonneg _⟩))
  have hβ : ∀ u v : Pt m, f (u+v) - f u - f v = DK.bilinear Q u v + DK.bilinear Q v u := by
    intro u v
    have h := DK.delta Q 0 u v
    simp only [zero_add,hQ,h0] at h
    linarith only [h]
  have hh : ∀ i j, |(Q.q i j + Q.q j i) * (N i:ℝ) * (N j:ℝ)| ≤ 3 * c := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 := hform (Pi.single i (N i:ℤ))
      have e : (∑ a, ∑ b, Q.q a b * (((Pi.single i (N i:ℤ) : Pt m) a:ℤ):ℝ) *
          (((Pi.single i (N i:ℤ) : Pt m) b:ℤ):ℝ)) = Q.q i i * (N i:ℝ) * (N i:ℝ) := by
        simp [Pi.single_apply]
      have hbnd := hb (Pi.single i (N i:ℤ)) (single_box N i)
      rw [h1,e] at hbnd
      have e3 : (Q.q i i + Q.q i i) * (N i:ℝ) * (N i:ℝ) =
          2 * (Q.q i i * (N i:ℝ) * (N i:ℝ)) := by ring
      rw [e3,abs_mul,abs_two]
      linarith only [hbnd,hc]
    · have h1 := hβ (Pi.single i (N i:ℤ)) (Pi.single j (N j:ℤ))
      have e1 : DK.bilinear Q (Pi.single i (N i:ℤ)) (Pi.single j (N j:ℤ)) =
          Q.q i j * (N i:ℝ) * (N j:ℝ) := by
        simp [DK.bilinear,Pi.single_apply]
      have e2 : DK.bilinear Q (Pi.single j (N j:ℤ)) (Pi.single i (N i:ℤ)) =
          Q.q j i * (N j:ℝ) * (N i:ℝ) := by
        simp [DK.bilinear,Pi.single_apply]
      have b1 := abs_le.mp (hb _ (pair_box N hij))
      have b2 := abs_le.mp (hb _ (single_box N i))
      have b3 := abs_le.mp (hb _ (single_box N j))
      have e3 : (Q.q i j + Q.q j i) * (N i:ℝ) * (N j:ℝ) =
          f (Pi.single i (N i:ℤ) + Pi.single j (N j:ℤ)) - f (Pi.single i (N i:ℤ)) -
            f (Pi.single j (N j:ℤ)) := by
        rw [h1,e1,e2]
        ring
      rw [e3]
      exact abs_le.mpr ⟨by linarith only [b1.1,b2.2,b3.2],by linarith only [b1.2,b2.1,b3.1]⟩
  have ht : ∀ i j, |(Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ)| ≤ 3 * c * ρ^2 := by
    intro i j
    have h3 := hh i j
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at h3
    rw [abs_mul,abs_mul]
    have hi : 0 ≤ ρ * (N i:ℝ) := (abs_nonneg _).trans (hy i)
    calc |Q.q i j + Q.q j i| * |(y i:ℝ)| * |(y j:ℝ)|
        ≤ |Q.q i j + Q.q j i| * (ρ * N i) * (ρ * N j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)) (hy j)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) hi)
      _ = (|Q.q i j + Q.q j i| * (N i:ℝ) * (N j:ℝ)) * ρ^2 := by ring
      _ ≤ 3 * c * ρ^2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ρ)
  have hsym : (∑ i, ∑ j, Q.q i j * (y i:ℝ) * (y j:ℝ)) =
      (1/2) * ∑ i, ∑ j, (Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ) := by
    have hswap : (∑ i, ∑ j, Q.q j i * (y i:ℝ) * (y j:ℝ)) =
        ∑ i, ∑ j, Q.q i j * (y i:ℝ) * (y j:ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hadd : (∑ i, ∑ j, (Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ)) =
        (∑ i, ∑ j, Q.q i j * (y i:ℝ) * (y j:ℝ)) +
          ∑ i, ∑ j, Q.q j i * (y i:ℝ) * (y j:ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hadd,hswap]
    ring
  rw [hform y,hsym,abs_mul]
  have hsum : |∑ i, ∑ j, (Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ)| ≤
      (m:ℝ)^2 * (3 * c * ρ^2) := by
    calc |∑ i, ∑ j, (Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ)|
        ≤ ∑ i, |∑ j, (Q.q i j + Q.q j i) * (y i:ℝ) * (y j:ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, 3 * c * ρ^2 :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ht i j)
      _ = (m:ℝ)^2 * (3 * c * ρ^2) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  have h12 : |(1/2:ℝ)| = 1/2 := abs_of_pos (by norm_num)
  rw [h12]
  have hnn : 0 ≤ (m:ℝ)^2 * ρ^2 * c := by positivity
  linarith only [hsum,hnn]

end DX
end FourTerm
