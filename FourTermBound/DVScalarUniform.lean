module

public import FourTermBound.DVEdgeTest
public import FourTermBound.DVMomentBill

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open DP
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {Atom Good : (Pt I.n → ℝ) → Prop}
  {a₀ : Pt I.n → ℝ} (D : Model I.sites (level b) (rate b) Atom Good a₀)

open Cubes Cubes.Count
variable {h : Pt I.n → ℝ}

def flat (h : Pt I.n → ℝ) (Q : Drawn A) (_ : Unit) (z : Pt A.total) : ℂ :=
  ↑(h (Q.R.site z))

def smoothed (V : Progressions A.total) (h : Pt I.n → ℝ) (R : Drawn A) :=
  |avg V.support (fun z => h (R.R.site z))|

lemma smoothed_formula (b : ℝ) (h : Pt I.n → ℝ) (V : Progressions A.total) (R : Drawn A) :
    smoothed V h R = level b * |avg V.support (fun z => h (R.R.site z)/level b)| := by
  have he (a : ℝ) : level b * |a| = |level b * a| := by rw [abs_mul,abs_of_pos (level_pos b)]
  rw [smoothed,he]
  rw [← avg.mul]
  simp only [mul_div_cancel₀ _ (level_pos b).ne']

theorem edge_controls (V : Progressions A.total) (h : Pt I.n → ℝ) :
    Controls (I:=A.box) (H.law call) (fun _ => True) (flat h) V (smoothed V h) := by
  refine fun R _ => ⟨abs_nonneg _,fun _ _ => ?_⟩
  change ‖cavg V.support (fun z => (h (R.R.site z):ℂ))‖ ≤ _
  rw [cavg.cast,Complex.norm_real,Real.norm_eq_abs,smoothed]

theorem scalar_slice (hb : B p ≤ b) (hc : H.Comparison call (b^32))
    (hv : DI.Slice (b^32) A.box V) (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (Twist A ((b^32)^60)) (rate b) h) :
    (H.law call).apply (smoothed V h) ≤ exp (-(b^29)) := by
  have hx := hc 1 (by decide) V hv _ (fun _ => edge_test_cap hh) _ (edge_tests hq)
  have he := (Complex.re_le_norm _).trans (hx.trans (second_bill (A.big.trans hb)))
  rw [edge_sample] at he
  have ht := first_moment (exp_pos _) he
  rw [show smoothed V h = _ from funext (smoothed_formula b h V),Rule.mul]
  exact (mul_le_mul_of_nonneg_left ht (level_pos b).le).trans (earn (A.big.trans hb))

theorem scalar_uniform (hb : B p ≤ b) (hc : H.Comparison call (b^32))
    (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (Twist A ((b^32)^60)) (rate b) h) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^4)) ∧
      ∀ V, DI.Slice b A.box V → Controls (I:=A.box) (H.law call)
        (fun _ => True) (flat h) V u := by
  apply uniform_at_scale (A.big.trans hb) (A.parameters.dim call |>.trans hb)
  · intro R _ _ _ z _
    change ‖(h (R.R.site z):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hh _
  exact fun W hw => ⟨_,H.edge_controls call W h,H.scalar_slice call hb hc hw hh hq⟩

end LiftLaw
end DN
end FourTerm
