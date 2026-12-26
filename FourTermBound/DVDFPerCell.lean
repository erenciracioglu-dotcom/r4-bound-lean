module

public import FourTermBound.DVDFReweight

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

open scoped ComplexConjugate
variable {R : Progressions m}

variable {P : Mesh.Partition I b} {A : Slopes I.n J.n} {j t : Pt J.n}
  {ω : DI.Sample.Path I.n J.n → ℝ}

open Mesh.Partition


/-- Only frequencies constant on the scaled columns contribute to the reference score. -/
def perCell (U : Fin n → ℕ) (T : Progressions m) (C : Progressions n)
    (M : Finset ℕ) (F : Pt n → ℝ) (φ : Slopes n m → Pt n → ℝ) :=
  avg (choices m U) fun A => avg C.support fun x => φ A x * kept C.support M F T A x

def Restricted (U : Fin n → ℕ) (T : Progressions m) (C : Progressions n)
    (M : Finset ℕ) (F : Pt n → ℝ) (b : ℝ) :=
  ∀ φ : Slopes n m → Pt n → ℝ, (∀ A x, 0 ≤ φ A x ∧ φ A x ≤ 1) →
    perCell U T C M F φ ≤ exp (-(5*b))

lemma per_cell (hb : 100 ≤ b) (h : Moduli b M) (hs : Settings I J N U S b)
    (P : Mesh.Partition I b) (X : Pt I.n) (hf : ∀ x ∈ I.sites, |f x| ≤ 4)
    (ht : Restricted U S (P.block X) M f b)
    (φ : Slopes I.n J.n → Pt I.n → ℝ) (hφ : ∀ A x, 0 ≤ φ A x ∧ φ A x ≤ 1) :
    avg (choices J.n U) (fun A => avg (window b J.n).support (fun j =>
      avg (P.block X).support (fun x =>
        φ A (x-displacement S A j)*P.surrogate M f x))) ≤
      exp (-(5*b)) + 2*exp (-(10*b)) := by
  have hp : (choices J.n U).Nonempty := ⟨_,stopped _ _⟩
  apply le_trans _ (add_le_add (ht φ hφ) le_rfl)
  unfold perCell
  rw [← avg.const hp (2*exp (-(10*b))),← avg.add]
  apply avg.mono
  intro A hA
  apply le_trans _ (cell_mean hb h hs P X hA (hφ A) hf)
  exact (avg.congr fun j _ => avg.congr fun x hx =>
    congrArg (fun a => φ A (x-displacement S A j)*a) (P.on_block hx M f)).le

lemma by_cells (hb : 100 ≤ b) (h : Moduli b M) (hs : Settings I J N U S b)
    (P : Mesh.Partition I b) (hf : ∀ x ∈ I.sites, |f x| ≤ 4)
    (ht : ∀ X, Restricted U S (P.block X) M f b)
    (φ : Slopes I.n J.n → Pt I.n → ℝ) (hφ : ∀ A x, 0 ≤ φ A x ∧ φ A x ≤ 1) :
    avg (choices J.n U) (fun A => avg (window b J.n).support (fun j =>
      avg I.sites (fun x =>
        φ A (x-displacement S A j)*P.surrogate M f x))) ≤
      exp (-(5*b)) + 2*exp (-(10*b)) := by
  by_contra! bad
  simp_rw [avg.commute (window b J.n).support I.sites,avg.commute (choices J.n U) I.sites] at bad
  obtain ⟨X,_,he⟩ := avg.class_select P.label ⟨_,I.origin⟩ bad
  rw [← P.support] at he
  have hu := per_cell hb h hs P X hf (ht X) φ hφ
  simp_rw [avg.commute (window b J.n).support (P.block X).support,
    avg.commute (choices J.n U) (P.block X).support] at hu
  exact he.not_ge hu

end DF.Translate
end FourTerm
