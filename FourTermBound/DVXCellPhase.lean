module

public import FourTermBound.DVXCellListed

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC

section general
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma re_cast (z : ℂ) : ((z.re:ℝ):ℂ) = ((1/2:ℝ):ℂ) * (z + conj z) := by
  rw [Complex.re_eq_add_conj]
  push_cast
  ring

lemma im_cast (z : ℂ) : ((z.im:ℝ):ℂ) = ((1/2:ℝ):ℂ) * (-Complex.I) * (z - conj z) := by
  apply Complex.ext
  · simp
    ring
  · simp

/-- A Fourier coefficient of the real part of `f` times `g` is at most the
mean of those of `f` times `g` and of the conjugate of `f` times `g`. -/
lemma coeff_re_le (C₀ : Pairing G) (f g : G → ℂ) (ξ : G) :
    ‖C₀.coeff (fun x => ((f x).re:ℂ) * g x) ξ‖ ≤
      (‖C₀.coeff (fun x => f x * g x) ξ‖ + ‖C₀.coeff (fun x => conj (f x) * g x) ξ‖)/2 := by
  have e : (fun x => ((f x).re:ℂ) * g x) =
      fun x => ((1/2:ℝ):ℂ) * (f x * g x + conj (f x) * g x) := by
    funext x
    rw [re_cast]
    ring
  rw [e,coeff_smul,coeff_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [norm_add_le (C₀.coeff (fun x => f x * g x) ξ)
    (C₀.coeff (fun x => conj (f x) * g x) ξ)]

/-- The same for the imaginary part. -/
lemma coeff_im_le (C₀ : Pairing G) (f g : G → ℂ) (ξ : G) :
    ‖C₀.coeff (fun x => ((f x).im:ℂ) * g x) ξ‖ ≤
      (‖C₀.coeff (fun x => f x * g x) ξ‖ + ‖C₀.coeff (fun x => conj (f x) * g x) ξ‖)/2 := by
  have e : (fun x => ((f x).im:ℂ) * g x) =
      fun x => (((1/2:ℝ):ℂ) * (-Complex.I)) *
        (f x * g x + (-1:ℂ) * (conj (f x) * g x)) := by
    funext x
    rw [im_cast]
    ring
  rw [e,coeff_smul,coeff_add,coeff_smul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),norm_neg,Complex.norm_I,mul_one]
  have h := norm_add_le (C₀.coeff (fun x => f x * g x) ξ)
    ((-1:ℂ) * C₀.coeff (fun x => conj (f x) * g x) ξ)
  rw [norm_mul,norm_neg,norm_one,one_mul] at h
  linarith only [h]

end general

variable {J : Box} {b σ : ℝ} {d : ℕ} {W I : Residue J → ℝ}

/-- The negative of a quadratic polynomial. -/
def negQuad (Q : _root_.FourTerm.Quad d) : _root_.FourTerm.Quad d :=
  ⟨-Q.c,fun i => -Q.l i,fun i j => -Q.q i j⟩

lemma negQuad_eval (Q : _root_.FourTerm.Quad d) (x : Pt d) :
    (negQuad Q).eval x = -(Q.eval x) := by
  simp only [negQuad,_root_.FourTerm.Quad.eval,neg_mul,sum_neg_distrib]
  ring

/-- The cell with the opposite quadratic phase. -/
def Cell.neg (A : Cell J b) : Cell J b :=
  ⟨A.d,A.V,A.m,A.c,negQuad A.Q,A.im,A.wide,A.small,A.dense⟩

lemma phase_neg (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ) (c : Pt J.n)
    (Q : _root_.FourTerm.Quad d) (y : Residue J) :
    phase J V m c (negQuad Q) y = conj (phase J V m c Q y) := by
  unfold phase
  rw [map_sum]
  apply sum_congr rfl
  intro v _
  rw [negQuad_eval,wave.neg]
  split_ifs
  · rfl
  · exact (map_zero _).symm

lemma Cell.neg_value (A : Cell J b) (y : Residue J) :
    A.neg.value y = conj (A.value y) :=
  phase_neg A.V A.m A.c A.Q y
lemma Cell.read_coeff (A : Cell J b) (g : Residue J → ℂ) (ξ : Residue J) :
    ‖(dual J).coeff (fun x => (A.read x:ℂ) * g x) ξ‖ ≤
      (‖(dual J).coeff (fun x => A.value x * g x) ξ‖ +
        ‖(dual J).coeff (fun x => A.neg.value x * g x) ξ‖)/2 := by
  have en : (fun x => A.neg.value x * g x) = fun x => conj (A.value x) * g x :=
    funext fun x => by rw [A.neg_value]
  rw [en]
  by_cases him : A.im = true
  · have e : (fun x => (A.read x:ℂ) * g x) = fun x => (((A.value x).im:ℝ):ℂ) * g x :=
      funext fun x => by
        unfold Cell.read
        rw [ite_eq_left him]
    rw [e]
    exact coeff_im_le (dual J) A.value g ξ
  · have e : (fun x => (A.read x:ℂ) * g x) = fun x => (((A.value x).re:ℝ):ℂ) * g x :=
      funext fun x => by
        unfold Cell.read
        rw [ite_eq_right him]
    rw [e]
    exact coeff_re_le (dual J) A.value g ξ

/-- The fixed list of cells in complex form: the listed cell is tied to
the significant character through its complex phase. The list has at most
twice `cellSteps b` cells. -/
theorem cell_phase_listed (hD : (10:ℝ)^600 ≤ b) (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b)
    (hw : ∀ y, |W y| ≤ 1) (hI : ∀ y, |I y| ≤ 1) (h0 : 0 < σ) (h1 : σ ≤ 1) :
    ∃ Y : Finset (Cell J b), Y.card ≤ 2 * cellSteps b ∧
      Most (exp (-(b^40)/2) * (16/σ^2)^4)
        (fun h => ∀ ξ, σ < ‖(dual J).coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ‖ →
          ∃ A ∈ Y, σ/(2*(cellSteps b:ℝ)^2) ≤
            ‖(dual J).coeff (fun x => A.value x * (I (x+h):ℂ)) ξ‖) := by
  obtain ⟨Y,hy,hm⟩ := cell_listed hD hn hi hw hI h0 h1
  refine ⟨Y ∪ Y.image Cell.neg,?_,hm.weaken ?_⟩
  · have h1 := card_union_le Y (Y.image Cell.neg)
    have h2 := card_image_le (s := Y) (f := Cell.neg)
    omega
  · intro h hh ξ hξ
    obtain ⟨A,hA,hτ⟩ := hh ξ hξ
    have hb := A.read_coeff (fun x => (I (x+h):ℂ)) ξ
    rcases le_total ‖(dual J).coeff (fun x => A.neg.value x * (I (x+h):ℂ)) ξ‖
      ‖(dual J).coeff (fun x => A.value x * (I (x+h):ℂ)) ξ‖ with hc | hc
    · exact ⟨A,mem_union_left _ hA,by linarith only [hτ,hb,hc]⟩
    · exact ⟨A.neg,mem_union_right _ (mem_image_of_mem _ hA),by linarith only [hτ,hb,hc]⟩

end DX
end FourTerm
