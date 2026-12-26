module

public import FourTermBound.DVDEEnvelope
public import FourTermBound.DVDEVariation
public import FourTermBound.DVTilePulse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Torus
variable {α : Type} {s : Finset α} {X : α → Vec m} {f : α → ℝ} {z w : Vec m}

variable {P P' : Progressions n} {w₀ : ℂ} {g : Pt n → ℂ}

def component (w : ℂ) (g : Pt n → ℂ) (z : Pt n) : ℝ :=
  ((w*g z).re+1)*(1/2)

lemma component_range (hw : ‖w₀‖ ≤ 1) (hg : ∀ z, ‖g z‖ ≤ 1) (z : Pt n) :
    0 ≤ component w₀ g z ∧ component w₀ g z ≤ 1 := by
  have hh : |(w₀*g z).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hg z)
  unfold component
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

lemma component_near (hw : ‖w₀‖ ≤ 1) (g : Pt n → ℂ) (x y : Pt n) :
    component w₀ g x - component w₀ g y ≤ ‖g x-g y‖ := by
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (w₀*(g x-g y)))
  rw [norm_mul,mul_sub,Complex.sub_re] at he
  unfold component
  linarith only [he,mul_le_of_le_one_left (norm_nonneg (g x-g y)) hw,
    norm_nonneg (g x-g y)]

lemma component_mean (w : ℂ) (g : Pt n → ℂ) (P : Progressions n) :
    avg P.support (component w g) = ((w * cavg P.support g).re+1)*(1/2) := by
  unfold component
  simp only [← cavg.mul,cavg.re,avg.mul_right,avg.add,avg.const P.present]

lemma component_pick (g : Pt n → ℂ) (P P' : Progressions n) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ gap P P' (fun x => (component w g x:ℂ)) = gap P P' g/2 := by
  obtain ⟨w,hw,he⟩ := DG.Tile.optimal (cavg P.support g-cavg P'.support g)
  refine ⟨w,hw,?_⟩
  rw [gap,gap,cavg.cast,cavg.cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    component_mean,component_mean]
  have h₁ : ((w * cavg P.support g).re+1)*(1/2) -
      ((w * cavg P'.support g).re+1)*(1/2) =
      ‖cavg P.support g-cavg P'.support g‖ / 2 := by
    rw [← he,mul_sub,Complex.sub_re]
    ring
  rw [h₁,abs_of_nonneg (by positivity)]

end Torus

end DE
end FourTerm
