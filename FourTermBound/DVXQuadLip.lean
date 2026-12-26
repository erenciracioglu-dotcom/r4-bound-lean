module

public import FourTermBound.DVTwists

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

/-- A real quadratic that is bounded by `M` on the integers of `[0,S)` moves
by at most `80 M |s - s'| / S` between two of them. -/
lemma quad_lip {α β γ M : ℝ} {S : ℕ}
    (h : ∀ s : ℤ, 0 ≤ s → s < S → |α + β * s + γ * (s:ℝ)^2| ≤ M)
    {s s' : ℤ} (hs : 0 ≤ s) (hs' : s < S) (ht : 0 ≤ s') (ht' : s' < S) :
    |(α + β * s + γ * (s:ℝ)^2) - (α + β * s' + γ * (s':ℝ)^2)| ≤
      80 * M * (|(s:ℝ) - s'| / S) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h s hs hs')
  have hSpos : (0:ℝ) < S := by
    have hi : (0:ℤ) < S := lt_of_le_of_lt hs hs'
    exact_mod_cast hi
  have a1 := abs_le.mp (h s hs hs')
  have a2 := abs_le.mp (h s' ht ht')
  have hsr : (0:ℝ) ≤ s := by exact_mod_cast hs
  have hsr' : (s:ℝ) ≤ S := by exact_mod_cast hs'.le
  have htr : (0:ℝ) ≤ s' := by exact_mod_cast ht
  have htr' : (s':ℝ) ≤ S := by exact_mod_cast ht'.le
  by_cases hsmall : S ≤ 2
  · by_cases he : s = s'
    · subst he
      rw [sub_self,sub_self,abs_zero,zero_div,mul_zero]
    · have hd : (1:ℝ) ≤ |(s:ℝ) - s'| := by
        have hi : (1:ℤ) ≤ |s - s'| := Int.one_le_abs (sub_ne_zero.mpr he)
        exact_mod_cast hi
      have hS2 : (S:ℝ) ≤ 2 := by exact_mod_cast hsmall
      have hq : (1:ℝ)/2 ≤ |(s:ℝ) - s'| / S := by
        rw [le_div_iff₀ hSpos]
        linarith only [hd,hS2]
      have hA : |(α + β * s + γ * (s:ℝ)^2) - (α + β * s' + γ * (s':ℝ)^2)| ≤ 2 * M := by
        rw [abs_le]
        constructor <;> linarith only [a1.1,a1.2,a2.1,a2.2]
      have hB : 80 * M * (1/2) ≤ 80 * M * (|(s:ℝ) - s'| / S) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) hM)
      linarith only [hA,hB,hM]
  · obtain ⟨h₀,hh1,hh2,hh3⟩ : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ 2*h₀ < S ∧ S ≤ 4*h₀ :=
      ⟨(S-1)/2,by omega,by omega,by omega⟩
    have hH1 : (1:ℝ) ≤ h₀ := by exact_mod_cast hh1
    have hSH : (S:ℝ) ≤ 4 * h₀ := by exact_mod_cast hh3
    have g0 : |α| ≤ M := by
      have hz := h 0 le_rfl (by omega)
      simpa using hz
    have g1 : |α + β * (h₀:ℝ) + γ * (h₀:ℝ)^2| ≤ M := by
      exact_mod_cast h (h₀:ℤ) (by omega) (by omega)
    have g2 : |α + β * (2*(h₀:ℝ)) + γ * (2*(h₀:ℝ))^2| ≤ M := by
      have hz := h (2*(h₀:ℤ)) (by omega) (by omega)
      push_cast at hz
      exact hz
    have b0 := abs_le.mp g0
    have b1 := abs_le.mp g1
    have b2 := abs_le.mp g2
    have hγ' : |γ * (h₀:ℝ)^2| ≤ 2 * M := by
      rw [abs_le]
      constructor <;> linarith only [b0.1,b0.2,b1.1,b1.2,b2.1,b2.2]
    have c2 := abs_le.mp hγ'
    have hβ' : |β * (h₀:ℝ)| ≤ 4 * M := by
      rw [abs_le]
      constructor <;> linarith only [b0.1,b0.2,b1.1,b1.2,c2.1,c2.2]
    have hγ : |γ| * (h₀:ℝ)^2 ≤ 2 * M := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (h₀:ℝ))] at hγ'
      exact hγ'
    have hβ : |β| * (h₀:ℝ) ≤ 4 * M := by
      rw [abs_mul,abs_of_nonneg (by linarith only [hH1] : (0:ℝ) ≤ h₀)] at hβ'
      exact hβ'
    have hb1 : |β| * S ≤ 16 * M := by
      have hx : |β| * S ≤ |β| * (4 * h₀) := mul_le_mul_of_nonneg_left hSH (abs_nonneg _)
      linarith only [hx,hβ]
    have hc1 : |γ| * (S:ℝ)^2 ≤ 32 * M := by
      have hx : |γ| * (S:ℝ)^2 ≤ |γ| * (4 * (h₀:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSpos.le hSH 2) (abs_nonneg _)
      have hy : |γ| * (4 * (h₀:ℝ))^2 = 16 * (|γ| * (h₀:ℝ)^2) := by ring
      linarith only [hx,hy,hγ]
    have hsum : |(s:ℝ) + s'| ≤ 2 * S := by
      rw [abs_le]
      constructor <;> linarith only [hsr,hsr',htr,htr']
    have key : |β + γ * ((s:ℝ) + s')| * S ≤ 80 * M := by
      have hx : |β + γ * ((s:ℝ) + s')| ≤ |β| + |γ| * (2 * S) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      have hy : |β + γ * ((s:ℝ) + s')| * S ≤ (|β| + |γ| * (2 * S)) * S :=
        mul_le_mul_of_nonneg_right hx hSpos.le
      have hz : (|β| + |γ| * (2 * S)) * S = |β| * S + 2 * (|γ| * (S:ℝ)^2) := by ring
      linarith only [hy,hz,hb1,hc1]
    have e : (α + β * s + γ * (s:ℝ)^2) - (α + β * s' + γ * (s':ℝ)^2) =
        ((s:ℝ) - s') * (β + γ * ((s:ℝ) + s')) := by ring
    rw [e,abs_mul]
    have hk : |β + γ * ((s:ℝ) + s')| ≤ 80 * M / S := by
      rw [le_div_iff₀ hSpos]
      exact key
    have hfin : |(s:ℝ) - s'| * |β + γ * ((s:ℝ) + s')| ≤ |(s:ℝ) - s'| * (80 * M / S) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    have hre : |(s:ℝ) - s'| * (80 * M / S) = 80 * M * (|(s:ℝ) - s'| / S) := by ring
    linarith only [hfin,hre]

/-- Along every coordinate line the function is a real quadratic. -/
def CoordQuad (n : ℕ) (g : Pt n → ℝ) : Prop :=
  ∀ (z : Pt n) (j : Fin n), ∃ α β γ : ℝ, ∀ s : ℤ,
    g (Function.update z j s) = α + β * s + γ * (s:ℝ)^2

lemma coord_quad_step {n : ℕ} {g : Pt n → ℝ} (hg : CoordQuad n g) {S : Fin n → ℕ} {M : ℝ}
    (hM : ∀ z : Pt n, (∀ j, 0 ≤ z j ∧ z j < S j) → |g z| ≤ M)
    {z : Pt n} (hz : ∀ j, 0 ≤ z j ∧ z j < S j) (j : Fin n) {s' : ℤ}
    (h0 : 0 ≤ s') (h1 : s' < S j) :
    |g z - g (Function.update z j s')| ≤ 80 * M * (|(z j:ℝ) - s'| / S j) := by
  obtain ⟨α,β,γ,he⟩ := hg z j
  have hbox (s : ℤ) (a : 0 ≤ s) (c : s < S j) : |α + β * s + γ * (s:ℝ)^2| ≤ M := by
    rw [← he s]
    apply hM
    intro i
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact ⟨a,c⟩
    · rw [Function.update_of_ne hi]
      exact hz i
  have e1 : g z = α + β * (z j:ℝ) + γ * (z j:ℝ)^2 := by
    rw [← he (z j),Function.update_eq_self]
  rw [e1,he s']
  exact quad_lip hbox (hz j).1 (hz j).2 h0 h1

/-- A function that is a quadratic along every coordinate line and bounded by
`M` on a box moves by at most `80 M η n` between two points of the box whose
coordinates differ by at most `η` times the sides. -/
lemma coord_quad_lip {n : ℕ} {g : Pt n → ℝ} (hg : CoordQuad n g) {S : Fin n → ℕ}
    {M η : ℝ} (hM : ∀ z : Pt n, (∀ j, 0 ≤ z j ∧ z j < S j) → |g z| ≤ M) (hη : 0 ≤ η)
    {z z' : Pt n} (hz : ∀ j, 0 ≤ z j ∧ z j < S j) (hz' : ∀ j, 0 ≤ z' j ∧ z' j < S j)
    (hc : ∀ j, |(z j:ℝ) - z' j| ≤ η * S j) :
    |g z - g z'| ≤ 80 * M * η * n := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z hz)
  have key : ∀ t : Finset (Fin n), ∀ y : Pt n, (∀ j, 0 ≤ y j ∧ y j < S j) →
      (∀ j, j ∉ t → y j = z' j) → (∀ j, |(y j:ℝ) - z' j| ≤ η * S j) →
      |g y - g z'| ≤ 80 * M * η * t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro y _ he _
      have hy : y = z' := funext fun j => he j (Finset.notMem_empty j)
      rw [hy,sub_self,abs_zero,Finset.card_empty,Nat.cast_zero,mul_zero]
    | insert a t ha ih =>
      intro y hy he hd
      have hy2 : ∀ j, 0 ≤ Function.update y a (z' a) j ∧
          Function.update y a (z' a) j < S j := by
        intro j
        rcases eq_or_ne j a with rfl | hj
        · rw [Function.update_self]
          exact hz' j
        · rw [Function.update_of_ne hj]
          exact hy j
      have h1 := coord_quad_step hg hM hy a (hz' a).1 (hz' a).2
      have h2 := ih (Function.update y a (z' a)) hy2
        (by
          intro j hj
          rcases eq_or_ne j a with rfl | hja
          · rw [Function.update_self]
          · rw [Function.update_of_ne hja]
            exact he j (fun hm => (Finset.mem_insert.mp hm).elim hja hj))
        (by
          intro j
          rcases eq_or_ne j a with rfl | hja
          · rw [Function.update_self,sub_self,abs_zero]
            exact mul_nonneg hη (Nat.cast_nonneg _)
          · rw [Function.update_of_ne hja]
            exact hd j)
      have hS : (0:ℝ) < S a := by
        have hi : (0:ℤ) < S a := lt_of_le_of_lt (hy a).1 (hy a).2
        exact_mod_cast hi
      have h3 : |(y a:ℝ) - z' a| / S a ≤ η := by
        rw [div_le_iff₀ hS]
        exact hd a
      have h4 : 80 * M * (|(y a:ℝ) - z' a| / S a) ≤ 80 * M * η :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hM0)
      have h5 : |g y - g z'| ≤ |g y - g (Function.update y a (z' a))| +
          |g (Function.update y a (z' a)) - g z'| := abs_sub_le _ _ _
      rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      have h6 : 80 * M * η * ((t.card:ℝ) + 1) = 80 * M * η + 80 * M * η * t.card := by ring
      linarith only [h1,h2,h4,h5,h6]
  have hfin := key Finset.univ z hz (fun j hj => absurd (Finset.mem_univ j) hj) hc
  rwa [Finset.card_univ,Fintype.card_fin] at hfin

end DX
end FourTerm
