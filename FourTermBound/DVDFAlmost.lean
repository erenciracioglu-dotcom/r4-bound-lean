module

public import FourTermBound.DVDFTrim
public import FourTermBound.DVDFHarmonic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}


lemma Harmonic.small (h : Harmonic q Z) (he : ∃ x, Z x ≠ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/10) (hv : V.step = 1)
    (hl : ∀ i, (q:ℝ) ≤ ε*V.len i) : ‖cavg V.support Z‖ ≤ 2*ε*n := by
  rw [V.average]
  apply zero_shifts (I:=V.box) hε hε' (cube n q) (cube_nonempty n h.pos) _ _
    (fun x => h.unit _) _
  · intro y hy i
    have hh := cube_mem.mp hy i
    exact le_trans (by exact_mod_cast (show |y i| ≤ (q:ℤ) by rw [abs_of_nonneg hh.1]; omega) :
      |(y i:ℝ)| ≤ q) (hl i)
  intro x
  have hh (y : Pt n) : V.point (x+y) = V.point x + y := by
    ext i
    simp [Progressions.point,hv,add_assoc]
  simp only [hh,h.add,cavg.mul,h.zero he,mul_zero]

def band (Λ : Finset (Pt n → ℂ)) (L : ℝ) : Prop :=
  ∀ Z ∈ Λ, ∃ q : ℕ, (q:ℝ) ≤ exp L ∧ Harmonic q Z

theorem almost (ht : band Λ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1/10) (hv : V.step = 1)
    (hl : ∀ i, exp (2*L) ≤ ε*V.len i) : Gram V.support Λ (2*ε*n) := by
  refine ⟨V.present,?_,?_,by positivity⟩
  · intro χ hx x _
    obtain ⟨_,_,hc⟩ := ht χ hx
    exact hc.unit x
  intro χ hx ψ hy he
  obtain ⟨q,hq,hχ⟩ := ht χ hx
  obtain ⟨d,hd,hψ⟩ := ht ψ hy
  apply (hχ.diff hψ).small (hψ.separate he) hε hε' hv
  intro i
  rw [Nat.cast_mul]
  apply (mul_le_mul hq hd (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,← two_mul]
  exact hl i

end DF.Fourier
end FourTerm
