module

public import FourTermBound.DVCubeWitness
public import FourTermBound.DVCoeffTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Cube
variable {κ : Type} [Fintype κ] [DecidableEq κ] {d j D : ℕ} {I : Box} {U : Fiber I d}
  {b k : ℝ} {S : Fin I.n → κ → Finset ℤ} {o : κ} {v : Option (Fin j) → κ → ℤ}
  {R : κ → κ → Pt d} {Z : Space U.W κ} {f : Space U.W κ → ℝ}

namespace Range
variable (h : Range U S b k)

include h in
theorem cube_mode (hD : 0 < D) (hd : (D:ℝ) ≤ exp b)
    (hv : Cube.Valid o v b) (hz : Fixed Z v)
    (hR : ∀ s t, smallRow (R s t) (exp (b^9))) (he : pair R Z.val ≠ 0)
    (g : Finset (Fin j) → Pt I.n → ℂ) (hg : ∀ s x, ‖g s x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => observation univ (vertex v) g L l Y X *
      character R D (polar o U (X+Y)))‖ ≤ exp (-(b^9)) := by
  have hb : 1 ≤ b := by linarith only [h.base]
  have ht := le_self_pow₀ hb (by decide : (9:ℕ) ≠ 0)
  have hk : (b^9)^4 ≤ k := by rw [← pow_mul]; exact h.cost
  obtain ⟨a,c,ha,hc,hu,hw⟩ := witness h.base h.rows.dim hv hz he
  exact screened (h.base.trans ht) (h.dim.trans ht) (h.rows.relax ht)
    hD (hd.trans (exp_monotone ht)) hk h.long h.ranked hR hw ha hc o _ _ _ L l Y
    (fun s _ => hg s) (fun s _ => hu s)

theorem cube_modes (hD : 0 < D) (hd : (D:ℝ) ≤ exp b)
    (hv : Cube.Valid o v b) (hz : Fixed Z v)
    (g : Finset (Fin j) → Pt I.n → ℂ) (hg : ∀ s x, ‖g s x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    matched (avg.rectangle S) (observation univ (vertex v) g L l Y)
      (fun X => pack D (h.sample o Y X+Z)) (fun X => pack D (h.sample o Y X)) b := by
  intro u h₁
  let R := unpack κ d u
  have hb : 1 ≤ b := by linarith only [h.base]
  have ha (s t : κ) : smallRow (R s t) (exp (b^9)) :=
    fun j => (pack_small h₁ s t j).trans (exp_monotone (pow_le_pow_right₀ hb (by decide : 5 ≤ 9)))
  simp only [Fourier.character,packed_character,Submodule.coe_add,character_add,← mul_assoc,
    cavg.mul_right]
  rw [← mul_sub_one,norm_mul,mul_comm]
  by_cases he : pair R Z.val = 0
  · simp only [character,show pair (unpack κ d u) Z.val = 0 from he,zero_div,wave.zero,sub_self,
      norm_zero,zero_mul]
    positivity
  have ht := norm_sub_le (character R D Z.val) 1
  simp only [character,wave.norm,norm_one] at ht
  exact mul_le_mul (by simpa only [character,one_add_one_eq_two] using ht)
    (h.cube_mode hD hd hv hz ha he g hg L l Y) (norm_nonneg _) (by norm_num)

/-- DM §3, any shift in the full real evaluation kernel, with arbitrary
bounded complex observations at the vertices and a linear phase. -/
theorem cube_shift (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hf : Profile f D b)
    (hv : Cube.Valid o v b) (hz : Fixed Z v)
    (g : Finset (Fin j) → Pt I.n → ℂ) (hg : ∀ s x, ‖g s x‖ ≤ 1)
    (L : Panel I.n κ →+ ℝ) (l : ℝ) (Y : Panel I.n κ) :
    ‖cavg (avg.rectangle S) (fun X => observation univ (vertex v) g L l Y X *
        f (h.sample o Y X+Z)) -
      cavg (avg.rectangle S) (fun X => observation univ (vertex v) g L l Y X *
        f (h.sample o Y X))‖ ≤ exp (-(b^2)) := by
  exact hf.compare h.base h.copies hD hd h.rows.present
    (fun X _ => observation_bound _ _ _ _ _ _ X (fun s _ => hg s)) (h.cube_modes hD hd hv hz g hg L l Y)

end Range
end DM
end FourTerm
