module

public import FourTermBound.DVXSharpFound
public import FourTermBound.DVXAtoms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b : ℝ} {D d : ℕ} {W : Residue J → ℝ}
  {V : Matrix (Fin d) (Fin J.n) ℤ} {M : Fin d → ℕ} {c : Pt J.n}
  {Q : _root_.FourTerm.Quad d}

/-- Logarithmic loss in the correlation of the inverse estimate before
rounding. -/
def sharpGap (b : ℝ) := DG.Model.sharpLoss b + 3*b^44 + 9*DG.Model.sharpRank b

/-- The inverse theorem on the cyclic group with the rank, the density and
the correlation before rounding. The progression also satisfies `Good`. -/
theorem residue_sharp (hD : (10:ℝ)^600 ≤ b) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ (d : ℕ) (V : Matrix (Fin d) (Fin J.n) ℤ) (M : Fin d → ℕ) (c : Pt J.n)
        (Q : _root_.FourTerm.Quad d),
      Progression.Good J V M b ∧ (d:ℝ) ≤ DG.Model.sharpRank b ∧
      exp (-(DG.Model.sharpLoss b))*Fintype.card (Padded J) ≤ (Progression.box M 1).card ∧
      exp (-(sharpGap b))*Fintype.card (Padded J) ≤
        ‖∑ v ∈ Progression.box M 1,
          (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)‖ := by
  obtain ⟨d,V,M,c,Q,hg,hr,hd,ht⟩ := DG.Model.sharp_found (W := fun z => W (lower J z))
    hD hi (fun _ => hw _) (hc.trans (cube_lower J (fun y => (W y:ℂ))).ge)
  refine ⟨d,V,M,c,Q,hg,hr,hd,?_⟩
  have he (v : Pt d) : lower J (Progression.point J V c v) =
      project J (c + vecMul v V) := by
    rw [Progression.point,Progression.linear,← map_add,lower_pad]
  simpa only [Progression.total,he,sharpGap] using ht

/-- From a correlation with a progression phase to a correlation with its
real or its imaginary part, in the mean of the cyclic group. -/
lemma phase_pick {e : ℝ} (hn : 0 < J.n) (W : Residue J → ℝ) (he : 0 ≤ e)
    (ht : e*Fintype.card (Padded J) ≤ ‖∑ v ∈ Progression.box M 1,
      (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v)‖) :
    ∃ im : Bool, e ≤ |avg univ (fun y => W y *
      (if im then (phase J V M c Q y).im else (phase J V M c Q y).re))| := by
  rw [← phase_sum] at ht
  have hre : (∑ y, (W y:ℂ) * phase J V M c Q y).re =
      ∑ y, W y * (phase J V M c Q y).re := by
    rw [Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
  have him : (∑ y, (W y:ℂ) * phase J V M c Q y).im =
      ∑ y, W y * (phase J V M c Q y).im := by
    rw [Complex.im_sum]
    simp only [Complex.im_ofReal_mul]
  have hz := Complex.norm_le_abs_re_add_abs_im (∑ y, (W y:ℂ) * phase J V M c Q y)
  rw [hre,him] at hz
  have hR : (0:ℝ) < Fintype.card (Residue J) := by exact_mod_cast Fintype.card_pos
  have h1 := mul_le_mul_of_nonneg_left (copies_two hn) he
  rcases le_total |∑ y, W y * (phase J V M c Q y).im| |∑ y, W y * (phase J V M c Q y).re|
    with hh | hh
  · refine ⟨false,?_⟩
    have hs : (∑ y, W y * (if false = true then (phase J V M c Q y).im
        else (phase J V M c Q y).re)) = ∑ y, W y * (phase J V M c Q y).re :=
      sum_congr rfl fun y _ => by simp
    rw [avg,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ hR,hs]
    linarith only [h1,ht,hz,hh]
  · refine ⟨true,?_⟩
    have hs : (∑ y, W y * (if true = true then (phase J V M c Q y).im
        else (phase J V M c Q y).re)) = ∑ y, W y * (phase J V M c Q y).im :=
      sum_congr rfl fun y _ => by simp
    rw [avg,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ hR,hs]
    linarith only [h1,ht,hz,hh]

/-- An atom whose progression has the rank and the density of the inverse
estimate before rounding. -/
structure SharpAtom (J : Box) (b : ℝ) extends Atom J b where
  small : (d:ℝ) ≤ DG.Model.sharpRank b
  dense : exp (-(DG.Model.sharpLoss b))*Fintype.card (Padded J) ≤
    (Progression.box M 1).card

/-- The inverse theorem on the cyclic group with a structured atom of
sharp rank and density. -/
theorem sharp_atom_inverse (hD : (10:ℝ)^600 ≤ b) (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b)
    (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ A : SharpAtom J b, exp (-(sharpGap b)) ≤ |avg univ (fun y => W y * A.read y)| := by
  obtain ⟨d,V,M,c,Q,hg,hr,hd,ht⟩ := residue_sharp hD hi hw hc
  obtain ⟨im,hp⟩ := phase_pick hn W (exp_pos _).le ht
  exact ⟨⟨⟨d,V,M,c,Q,im,hg⟩,hr,hd⟩,hp⟩

end DX
end FourTerm
