module

public import FourTermBound.DVXInverseTest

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

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  rw [wave]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The quadratic phase carried by a progression of the cyclic group. It is
zero off the progression. -/
def phase (J : Box) (V : Matrix (Fin d) (Fin J.n) ℤ) (M : Fin d → ℕ) (c : Pt J.n)
    (Q : _root_.FourTerm.Quad d) (y : Residue J) : ℂ :=
  ∑ v ∈ Progression.box M 1, if project J (c + vecMul v V) = y then wave (Q.eval v) else 0

lemma phase_sum (W : Residue J → ℝ) :
    (∑ y, (W y:ℂ) * phase J V M c Q y) =
      ∑ v ∈ Progression.box M 1, (W (project J (c + vecMul v V)):ℂ) * wave (Q.eval v) := by
  simp only [phase,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]

lemma phase_norm (h : Progression.Proper J V M) (y : Residue J) :
    ‖phase J V M c Q y‖ ≤ 1 := by
  rw [phase,← sum_filter]
  have hc : (filter (fun v => project J (c + vecMul v V) = y)
      (Progression.box M 1)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    rw [mem_filter] at hu hv
    have he := hu.2.trans hv.2.symm
    simp only [map_add] at he
    exact inj_residue h (mem_coe.mpr hu.1) (mem_coe.mpr hv.1) (add_left_cancel he)
  apply (norm_sum_le _ _).trans
  simp only [wave_norm,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

/-- A progression of the cyclic group, good in the padded group, with a
quadratic phase and a choice of real or imaginary part. -/
structure Atom (J : Box) (b : ℝ) where
  d : ℕ
  V : Matrix (Fin d) (Fin J.n) ℤ
  M : Fin d → ℕ
  c : Pt J.n
  Q : _root_.FourTerm.Quad d
  im : Bool
  good : Progression.Good J V M b

def Atom.value (A : Atom J b) (y : Residue J) : ℂ := phase J A.V A.M A.c A.Q y

def Atom.read (A : Atom J b) (y : Residue J) : ℝ :=
  if A.im then (A.value y).im else (A.value y).re

lemma Atom.read_cap (A : Atom J b) (y : Residue J) : |A.read y| ≤ 1 := by
  have h := phase_norm (c := A.c) (Q := A.Q) A.good.proper y
  unfold Atom.read
  split
  · exact (Complex.abs_im_le_norm _).trans h
  · exact (Complex.abs_re_le_norm _).trans h

lemma copies_two (hn : 0 < J.n) :
    2 * (Fintype.card (Residue J):ℝ) ≤ Fintype.card (Padded J) := by
  have hk : 2 ≤ Fintype.card (Copies J) := by
    rw [show Fintype.card (Copies J) = 4^J.n by simp]
    calc 2 ≤ 4^1 := by norm_num
      _ ≤ 4^J.n := Nat.pow_le_pow_right (by norm_num) hn
  have hc : (Fintype.card (Padded J):ℝ) =
      Fintype.card (Copies J) * Fintype.card (Residue J) := by
    rw [← glue_card,Fintype.card_prod]
    push_cast
    ring
  rw [hc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (Nat.cast_nonneg _)

/-- The inverse theorem on the cyclic group with a structured atom: a
bounded function with a large cube correlates with the real or the
imaginary part of a progression phase. -/
theorem atom_inverse (h : DG.Model.SmallDoubling D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ A : Atom J b, exp (-(b^170)) ≤ |avg univ (fun y => W y * A.read y)| := by
  obtain ⟨d,V,M,c,Q,hg,ht⟩ := residue_phase h hb hd hn hi hw hc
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
  have h1 := mul_le_mul_of_nonneg_left (copies_two hn) (exp_pos (-(b^170))).le
  rcases le_total |∑ y, W y * (phase J V M c Q y).im| |∑ y, W y * (phase J V M c Q y).re|
    with hh | hh
  · refine ⟨⟨d,V,M,c,Q,false,hg⟩,?_⟩
    have hs : (∑ y, W y * Atom.read (⟨d,V,M,c,Q,false,hg⟩ : Atom J b) y) =
        ∑ y, W y * (phase J V M c Q y).re :=
      sum_congr rfl fun y _ => by simp [Atom.read,Atom.value]
    rw [avg,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ hR,hs]
    linarith only [h1,ht,hz,hh]
  · refine ⟨⟨d,V,M,c,Q,true,hg⟩,?_⟩
    have hs : (∑ y, W y * Atom.read (⟨d,V,M,c,Q,true,hg⟩ : Atom J b) y) =
        ∑ y, W y * (phase J V M c Q y).im :=
      sum_congr rfl fun y _ => by simp [Atom.read,Atom.value]
    rw [avg,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ hR,hs]
    linarith only [h1,ht,hz,hh]

end DX
end FourTerm
