module

public import FourTermBound.DVDMRefresh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



namespace Strip
variable {x : ℝ} {j : Fin I.n} {r : Vec I.n} {c : ℝ}

lemma diameter {Y : Finset ℤ} {D : ℝ} (hD : 0 ≤ D) (hy : ∀ y ∈ Y, ∀ z ∈ Y, |(y:ℝ)-z| ≤ D) :
    (Y.card:ℝ) ≤ D+1 := by
  by_cases hn : Y.Nonempty
  · have hs : Y ⊆ Icc (Y.min' hn) (Y.max' hn) := by
      intro t ht
      exact mem_Icc.mpr ⟨min'_le Y t ht,le_max' Y t ht⟩
    have he := hy _ (max'_mem Y hn) _ (min'_mem Y hn)
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_eq_max]
    have h₁ := min'_le_max' Y hn
    rw [max_eq_left (by omega)]
    push_cast
    linarith only [(abs_le.mp he).2]
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  linarith only [hD]

lemma change_height (r : Vec I.n) (c : ℝ) (i : Pt I.n) (j : Fin I.n) (t u : ℤ) :
    height r c (normalized I (Function.update i j t)) -
      height r c (normalized I (Function.update i j u)) =
        r j * ((t:ℝ)-u) / (I.H j:ℝ) := by
  rw [height,height,add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single j]
  · simp only [normalized,Function.update_self]
    ring
  · intro l _ hl
    simp [normalized,hl]
  · simp

lemma bound (hn : (I.n:ℝ) ≤ x) (hr : 1 ≤ 2*(I.n:ℝ)*|r j|)
    (i : Pt I.n) (c : ℝ) (t u : ℤ)
    (ht : |height r c (normalized I (Function.update i j t))| ≤ 2*eta x)
    (hu : |height r c (normalized I (Function.update i j u))| ≤ 2*eta x) :
    |(t:ℝ)-u| ≤ 8*x*eta x*I.H j := by
  have hh : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have he := (abs_sub _ _).trans (add_le_add ht hu)
  rw [change_height,abs_div,abs_mul,abs_of_pos hh,div_le_iff₀ hh] at he
  have hr' : 1 ≤ 2*x*|r j| := hr.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hn]) (abs_nonneg _))
  have hx := (Nat.cast_nonneg _).trans hn
  apply (le_mul_of_one_le_left (abs_nonneg _) hr').trans
  rw [mul_assoc (2*x)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring))

end Strip
end DT
end FourTerm
