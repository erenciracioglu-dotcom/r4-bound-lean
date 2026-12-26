module

public import FourTermBound.DVDEPosition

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

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

variable {e : ℕ}

variable (h : Setting I b) (C : Position I b F g D o e)
include h C

lemma Position.again (hj : Known C.S j) (ht : DJ.Mode F b j T)
    (hv : Child I D o q V) (hw : Child I D o q W)
    (he : ((D*q:ℕ):ℝ) ≤ exp (b^34))
    (hm : 2*exp (-(2*b^6)) ≤ gap V W (modeValue g j T)) (hp : Matches D p o) :
    Nonempty (Position I b F g (D*q) p (e+1)) := by
  have hb := h.base
  have h₁ := basic hb (by decide : 0 < 6)
  have h₂ := scale_low hb
  have h₃ : b^3 ≤ b^6 := pow_le_pow_right₀ (one hb) (by decide)
  have ha : 2*exp (-(scale b)) ≤ gap V W (modeValue g j T) :=
    le_trans (mul_le_mul_of_nonneg_left
      (exp_monotone (by linarith only [h₂,h₁,hb])) (by norm_num)) hm
  have hu (x) : ‖modeValue g j T x‖ ≤ 1 := by
    rw [modeValue,norm_mul,wave.norm,mul_one]
    exact ht.cap _
  obtain ⟨a,ha',c,hc⟩ := Torus.witness hv.sub hw.sub C.linear (C.fixed j T hj ht)
    hu ha (scale_base hb) (by linarith only [C.size,h₃,h₂,h₁,hb]) (price hb C.size)
  have h₄ := basic hb (by decide : 0 < 21)
  have hd : (V.step:ℝ) ≤ exp (b^34) := by rwa [hv.step]
  have hg := (hv.pair hw).separate hv.lower hw.lower
    (by linarith only [hb,h₄]) (h.dim.trans h₄) (h.relative hd) hc
  rw [hv.step] at hg
  have hs : cell I (D*q) p ⊆ cell I D o := cell_subset hp
  refine ⟨⟨C.S,C.rows.restrict hs,C.U,C.linear,C.size,?_,C.t+1,
    C.stretch.next ((large hb).trans h₄)
      (C.size.trans (pow_le_pow_right₀ (one hb) (by decide))) ha' hg,?_⟩⟩
  · intro j' T' hj' ht' x hx y hy
    exact C.fixed _ _ hj' ht' x (hs hx) y (hs hy)
  push_cast
  linarith only [C.account]

end Branch

end DE
end FourTerm
