module

public import FourTermBound.DVDFPerCell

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

lemma signed_cap (hb : 100 ≤ b) (h : Moduli b M) (hn : (I.n:ℝ) ≤ b)
    (P : Mesh.Partition I b) (hf : ∀ x ∈ I.sites, |f x| ≤ 4)
    (hw : ∀ z, 0 ≤ ω z ∧ ω z ≤ 1) (z : DI.Sample.Path I.n J.n) (x : Pt I.n) :
    |ω z*P.surrogate M f x| ≤ exp (b^20)*4 := by
  rw [abs_mul,abs_of_nonneg (hw z).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hw z).2).trans
  by_cases hx : x ∈ I.sites
  · rw [P.on_block (P.self hx)]
    exact full_cap h hb hn (P.block x).present (fun y hy => hf y (P.subset _ hy)) _ (by norm_num)
  simp only [surrogate,onBox,ite_eq_right hx,abs_zero]
  positivity

lemma translate_margin (hb : 100 ≤ b) :
    exp (-(5*b))+2*exp (-(10*b))+exp (-(10*b)) ≤ exp (-(4*b)) := by
  apply le_trans _ (show 4*exp (-(5*b)) ≤ exp (-(4*b)) from by
    apply (mul_le_mul_of_nonneg_right (show 4 ≤ exp b by
      linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith)
  linarith only [exp_monotone (show -(10*b) ≤ -(5*b) by linarith only [hb])]

theorem cell_reduction (hb : 100 ≤ b) (h : Moduli b M) (hs : Settings I J N U S b)
    (P : Mesh.Partition I b) (hf : ∀ x ∈ I.sites, |f x| ≤ 4)
    (ht : ∀ X, Restricted U S (P.block X) M f b) (hw : ∀ z, 0 ≤ ω z ∧ ω z ≤ 1) :
    score I U S ω (P.surrogate M f) ≤ exp (-(4*b)) := by
  have ho : Paths.Off I.sites (P.surrogate M f) := by
    intro x hx
    simp [surrogate,onBox,hx]
  have hp : (choices J.n U).Nonempty := ⟨_,stopped _ _⟩
  have hi : I.sites.Nonempty := ⟨_,I.origin⟩
  rw [score,path_avg]
  simp_rw [Paths.sampled,← avg.mul]
  apply le_trans _ (translate_margin hb)
  apply (avg.mono (fun A _ => avg.mono (fun x _ =>
    step_mean hb hs (fun t => signed_cap hb h hs.ambient.2 P hf hw (A,x) (site (A,x) t))))).trans
  simp_rw [avg.add,avg.const hi,avg.const hp]
  apply add_le_add_left
  simp_rw [avg.commute I.sites S.support,avg.commute I.sites (window b J.n).support,
    avg.commute (choices J.n U) S.support,recenter (S:=S) ho]
  apply avg.bound S.present
  intro t _
  exact by_cells hb h hs P hf ht (fun A => reweight I ω A t) (fun A => weight_bound hw A t)

end DF.Translate
end FourTerm
