module

public import FourTermBound.DVFrontControl

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 150000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

namespace Smooth
variable (S : J.Smooth R (b^3))

variable (G : DQ.Branch (J.raw R)) (e : Assign A 0 (modulusOf J R G))

def screen (X : Table I.n 0) : ℂ :=
  let x := site (I:=I) X ∅
  if permit J R G e x then (S.front h x:ℂ) else 0

lemma modulus_cost (hg : (G.g:ℝ) ≤ exp ((b^3)^25)) :
    (modulusOf J R G:ℝ) ≤ exp (b^76) := by
  rw [modulusOf,Nat.cast_mul]
  rw [← pow_mul] at hg
  have he : (J.V.step:ℝ) ≤ exp (b^1) := by rw [pow_one];exact J.fits.step
  exact (mul_le_mul he hg (Nat.cast_nonneg _) (exp_pos _).le).trans
    (two_cost (A.big.trans J.room) (by decide) (by decide))

include call in
lemma support (X : Table I.n 0) (hx : S.screen h G e X ≠ 0) :
    ∀ s, innerSite A (site (I:=I) X s) := by
  intro s
  rw [Subsingleton.elim s ∅]
  refine base_inner (A:=A) (site (I:=I) X ∅) call ?_
  intro he
  exact hx (by simp [screen,front,he])

include call in
lemma smooth_screen (hg : (G.g:ℝ) ≤ exp ((b^3)^25)) (hm : exp (-(b^6)) ≤ A.μ) :
    SmoothWeight A (b^14) (modulusOf J R G) (S.screen h G e) := by
  have hl := A.big.trans J.room
  refine ⟨?_,?_,fun X _ => S.support h call G e X,?_⟩
  · rw [← pow_mul]
    exact (modulus_cost G hg).trans (increase hl (by decide))
  · intro X hx
    by_cases ht : S.screen h G e X = 0
    · rw [ht,norm_zero]
      exact (exp_pos _).le
    have ha := inner_here call.width.le (S.support h call G e X ht ∅)
    have hh := site_mem hx ∅
    have hv := S.front_control h call hm hh hh ha ha (le_refl (0:ℝ))
      (fun _ => by rw [sub_self,abs_zero]) (fun _ => by rw [sub_self,abs_zero])
    simp only [screen,← pow_mul]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact hv.first.trans (increase hl (by decide))
    rw [norm_zero]
    exact (exp_pos _).le
  intro X hx Y hy ha hb' hd t₁ ht hs he
  simp only [screen,permit_congr J R G (hd ∅) e,← pow_mul]
  split
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hv := S.front_control h call hm (site_mem hx ∅) (site_mem hy ∅)
      (ha ∅) (hb' ∅) ht (hs ∅) (he ∅)
    exact hv.variation.trans (mul_le_mul_of_nonneg_right (increase hl (by decide)) ht)
  rw [sub_self,norm_zero]
  positivity

end Smooth
end Segment
end DN
end FourTerm
