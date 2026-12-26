module

public import FourTermBound.DVDEComponent
public import FourTermBound.DVDEKnown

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

variable {T : Forms n}

lemma threshold (hl : 100 ≤ L) (hR : 10000*L*(1+m) ≤ R) :
    2*(exp (-(60*L))+exp (-(2*(100*L)))) +
      ((Signal.band (2*(100*L)) m).card:ℝ)*(2*exp (-R)) < exp (-L) := by
  have hm : 0 ≤ L*m := mul_nonneg (by linarith only [hl]) (Nat.cast_nonneg _)
  have hc := Signal.band_size (by linarith only [hl] : 100 ≤ 2*(100*L)) m
  have he : ((Signal.band (2*(100*L)) m).card:ℝ)*exp (-R) ≤ exp (-(60*L)) := by
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hm,hR,hl]
  have h₁ : 6*exp (-(60*L)) < exp (-L) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by linarith only [hl,add_one_le_exp (59*L)] : 6 < exp (59*L)) (exp_pos _))
    rw [← exp_add,exp_le_exp]
    linarith
  linarith only [he,h₁,exp_monotone (by linarith only [hl] : -(2*(100*L)) ≤ -(60*L))]

theorem detect {s : Finset (Pt n)} {f : Pt n → ℝ} {X : Pt n → Vec m}
    (hs : s = P.support ∪ P'.support) (hf : UnitValue s f)
    (hr : Regular s X f (100*L) (exp (-(60*L))))
    (hh : exp (-L) ≤ gap P P' (fun z => (f z:ℂ)))
    (hl : 100 ≤ L) (hm : (m:ℝ) ≤ 100*L) (hR : 10000*L*(1+m) ≤ R) :
    ∃ p : Pt m, smallRow p (exp R) ∧
      2*exp (-R) ≤ gap P P' (fun z => wave (rowValue p (X z))) := by
  have hv : s.Nonempty := by rw [hs]; exact P.present.mono (subset_union_left)
  let W := test hv X hf (100*L)
  let b := 2*(100*L)
  have hb : 100 ≤ b := by unfold b; linarith only [hl]
  have hw : Data W b := data hv hf (by linarith only [hl]) hm X
  let u (p : Pt m) (x : Pt n) := Signal.mode b W p * wave (rowValue p (X x))
  have ha (x : Pt n) (hx : x ∈ P.support ∪ P'.support) :
      ‖(f x:ℂ)-∑ p ∈ Signal.band b m, u p x‖ ≤ exp (-(60*L))+exp (-b) := by
    rw [← hs] at hx
    apply (norm_sub_le_norm_sub_add_norm_sub _ (W.F 0 (X x):ℂ) _).trans
    apply add_le_add _ (Signal.mode_approx hb hw _)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact accurate hv hf hr (exp_pos _).le hx
  obtain ⟨p,hp,h₁⟩ := gap.pick ha ((threshold hl hR).trans_le hh)
  have hn : 0 ≤ L*m := mul_nonneg (by linarith only [hl]) (Nat.cast_nonneg _)
  refine ⟨p,fun i => (Signal.band_height hb hp i).trans
    (exp_monotone (by unfold b; linarith only [hl,hR,hn])),?_⟩
  apply h₁.trans
  unfold gap
  simp only [u,cavg.mul,← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Signal.mode_bound _ _ _)

end Torus

end DE
end FourTerm
