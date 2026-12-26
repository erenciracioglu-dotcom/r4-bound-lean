module

public import FourTermBound.DVDFAlmost
public import FourTermBound.DVDFTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Translate
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r L : ℝ}
  {E F : Pt n → ℝ} {x y : Pt n} {T : Progressions m} {z w : Pt m}
  {V W : Slopes n m} {C : Progressions n} {U : Fin I.n → ℕ}
  {S : Progressions J.n} {M : Finset ℕ} {f g : Pt I.n → ℝ}

open DF.Fourier
variable {B : Finset (Pt n)} {Λ : Finset (Pt n → ℂ)} {χ : Pt n → ℂ}


def displacement (T : Progressions m) (V : Slopes n m) (z : Pt m) :=
  motion V (Dq T z)

lemma displ_add (T : Progressions m) (V : Slopes n m) (z w : Pt m) :
    displacement T V (z+w) = displacement T V z + displacement T V w := by
  have he : Dq T (z+w) = Dq T z + Dq T w := by
    ext i
    simp [Dq,mul_add]
  rw [displacement,he,map_add]
  rfl

lemma displ_match (T : Progressions m) (V : Slopes n m) (h : Matches q z w) :
    Matches q (displacement T V z) (displacement T V w) := by
  intro i
  simp only [displacement,motion,Dq,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← sum_sub_distrib,
    ← sub_mul,← mul_sub]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h j) _) _

lemma composed (h : Harmonic q χ) (T : Progressions m) (V : Slopes n m) :
    Harmonic q (fun z => χ (displacement T V z)) :=
  ⟨h.pos,fun _ => h.unit _,fun _ _ => by rw [displ_add,h.add],
    fun _ _ he => h.periodic _ _ (displ_match T V he)⟩

def fixed (T : Progressions m) (V : Slopes n m) (χ : Pt n → ℂ) :=
  ∀ z, χ (displacement T V z) = 1

def gate (T : Progressions m) (V : Slopes n m) (χ : Pt n → ℂ) (x : Pt n) :=
  if fixed T V χ then χ x else 0

lemma restrict_character (h : Harmonic q χ) (T : Progressions m) (V : Slopes n m) (x : Pt n)
    (he : 0 ≤ ε) (he' : ε ≤ 1/10) (R : Progressions m) (hr : R.step = 1)
    (hl : ∀ i, (q:ℝ) ≤ ε*R.len i) :
    ‖cavg R.support (fun z => χ (x+displacement T V z)) - gate T V χ x‖ ≤ 2*ε*m := by
  unfold gate
  by_cases hh : fixed T V χ
  · rw [ite_eq_left hh]
    unfold fixed at hh
    simp only [h.add,hh,mul_one,cavg.const R.present,sub_self,norm_zero]
    positivity
  rw [ite_eq_right hh,sub_zero]
  unfold fixed at hh
  push Not at hh
  simp only [h.add,cavg.mul,norm_mul,h.unit,one_mul]
  exact (composed h T V).small hh he he' hr hl

end DF.Translate
end FourTerm
