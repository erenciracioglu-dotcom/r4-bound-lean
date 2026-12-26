module

public import FourTermBound.DVBoundary
public import FourTermBound.DVAffineRoute
public import FourTermBound.DVReindex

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


lemma box_shift {y : Pt I.n} {E F : Pt I.n → ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*I.H i) (hl : 0 ≤ L)
    (hE : ∀ x ∈ I.sites, E x ≤ L) (hF : ∀ x ∈ I.sites, -F x ≤ L)
    (hh : ∀ x ∈ I.interior ε, E (x+y) = F x) :
    avg I.sites E ≤ avg I.sites F + 4*ε*I.n*L := by
  have h₁ := Box.interior_shift_sum he he' hy E hl hE
  have h₀ (i : Fin I.n) : |((0:Pt I.n) i:ℝ)| ≤ ε*I.H i := by
    simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
    positivity
  have h₂ := Box.interior_shift_sum he he' h₀ (fun x => -F x) hl hF
  rw [sum_congr rfl hh] at h₁
  simp only [sum_neg_distrib,add_zero] at h₂
  have hp : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  rw [avg,avg,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂]

lemma real_avg (V : Progressions n) (f : Pt n → ℝ) :
    avg V.support f = avg V.box.sites (fun z => f (V.point z)) := by
  rw [← V.image_point,avg,avg,card_image_of_injective _ V.inj_point,sum_image V.inj_point.injOn]

def Dq (C : Progressions n) (y : Pt n) : Pt n := fun i => C.step*y i

lemma shift (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*C.len i) (hl : 0 ≤ L)
    (hE : ∀ x, E x ≤ L) (hF : ∀ x, -F x ≤ L)
    (hh : ∀ x, E (x+Dq C y) = F x) :
    avg C.support E ≤ avg C.support F + 4*ε*n*L := by
  rw [real_avg,real_avg]
  refine box_shift (I:=C.box) he he' hy hl (fun _ _ => hE _) (fun _ _ => hF _) ?_
  intro x _
  have ht : C.point (x+y) = C.point x + Dq C y := by
    ext i
    simp [Progressions.point,Dq,add_assoc,mul_add]
  rw [ht,hh]

lemma site_shift (he : 0 ≤ ε) (he' : ε ≤ 1/10) (hc : C.step = 1)
    (hy : ∀ i, |(y i:ℝ)| ≤ ε*C.len i) (hl : 0 ≤ L)
    (hE : ∀ x, 0 ≤ E x ∧ E x ≤ 1) (hF : ∀ x, |F x| ≤ L) :
    avg C.support (fun x => E (x-y)*F x) ≤
      avg C.support (fun x => E x*F (x+y)) + 4*ε*n*L := by
  have ha (x z) : |E x*F z| ≤ L := by
    rw [abs_mul,abs_of_nonneg (hE x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hE x).2).trans (hF z)
  apply shift he he' hy hl (fun _ => (le_abs_self _).trans (ha _ _))
    (fun _ => (neg_le_abs _).trans (ha _ _))
  intro x
  have ht : Dq C y = y := by ext i; simp [Dq,hc]
  rw [ht,add_sub_cancel_right]

end DF.Translate
end FourTerm
