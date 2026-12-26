module

public import FourTermBound.DVDDVanish
public import FourTermBound.DVDDError
public import FourTermBound.DVQuadraticRoom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

/-- The lattice and approximation input before the last restriction. -/
def TwoScales (D : ℕ) : Prop :=
  ∀ (J : Box) (N : ℕ) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b →
    Sides J N → b^200000 ≤ log N →
    ∀ (d : ℕ) (G : Law d 1) (X : Line J.n d) (c : Vec d)
      (Z : Pt J.n → ℝ) (φ : Vec d → ℂ),
      (d:ℝ) ≤ b^290 → LowLaw G (b^292) → Quadratic Z → Amplitude φ (b^292) →
      exp (-(b^291)) ≤ ‖cavg J.sites (fun y => reading φ G (X y+c) (Z y))‖ →
      ∀ P, Polar G X Z P →
      ∃ U V F q, V ≤ U ∧ VerticalGenerators U (b^900) ∧ Short J X V (b^910) ∧
        Nonempty (Sections J X V (b^1240)) ∧ Approximation J X U P F q (b^900)

lemma low_raise (h : LowLaw G L) (hl : L ≤ B) : LowLaw G B := by
  intro x y s t hs ht hx hy j
  exact (h x y _ _ hs ht hx hy j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_monotone hl) hs) ht)

attribute [local irreducible] npowRec in
theorem TwoScales.factor (h : TwoScales D) : Factorization D := by
  intro J N b hb hd hs hl d G X c Z φ hh hg hz hφ hv
  obtain ⟨P,hp⟩ := has_polar G X hz
  obtain ⟨U,V,F,q,hle,hU,hV,⟨E⟩,ha⟩ := h J N b hb hd hs hl d G X c Z φ hh hg hz hφ hv P hp
  have he : 1 ≤ b := by linarith only [hb]
  have hx : b ≤ b^900 := le_self_pow₀ he (by decide)
  have hw : b^900 ≤ b^1240 := pow_le_pow_right₀ he (by decide)
  have h₁ : 3*b^900+2 ≤ b^910 := by
    linarith only [DG.power_room hb (by decide : 900 < 910),hx,hb]
  have h₂ : b^900+(b^1240+b^1240)+1 ≤ b^1500 := by
    linarith only [DG.power_room hb (by decide : 1240 < 1500),hx,hb,hw]
  have hr := ha.restrict hp (low_raise hg (pow_le_pow_right₀ he (by decide))) hU hV hle h₁
  exact E.factor hr ha.symm ha.integer ha.pos ha.cost hz (pow_le_pow_right₀ he (by decide))
    h₂ (ha.slow hp E hle (by positivity) (by linarith only [h₂]))

end DD
end FourTerm
