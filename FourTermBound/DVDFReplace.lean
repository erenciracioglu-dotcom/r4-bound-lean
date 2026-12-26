module

public import FourTermBound.DVDFSurrogate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DF.Mesh
variable {I : Box}  {a b : ℝ}

variable {X Y : Pt I.n} {V : Progressions I.n}

open DF.Fourier Smoothing
namespace Partition
variable {M : Finset ℕ} {f : Pt I.n → ℝ}
variable (P : Partition I b)

open DI.Sample
variable {J : Box} {N : ℕ} {U : Fin I.n → ℕ} {S : Progressions J.n}
  {W : DI.Sample.Path I.n J.n → ℝ} {g : Pt I.n → ℝ} {c u : ℝ}


def score (I : Box) {m : ℕ} (U : Fin I.n → ℕ) (S : Progressions m)
    (W : DI.Sample.Path I.n m → ℝ) (f : Pt I.n → ℝ) :=
  (rule I m U).apply (fun z => W z * Paths.sampled f S.support z)

lemma long_axes (hs : Settings I J N U S b) (hb : 100 ≤ b) : I.Long (b^22) := by
  intro i
  have hh := pow_le_pow_right₀ (show 1 ≤ b by linarith only [hb]) (by decide : (22:ℕ) ≤ 23)
  linarith only [hs.long i,hs.short,hh,show 0 ≤ b^22 by positivity]

lemma weighted (h : Moduli b M) (hb : 100 ≤ b) (hs : Settings I J N U S b)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1) :
    |score I U S W (onBox I f) - score I U S W (P.surrogate M f)| ≤ exp (-(20*b)) := by
  have he := (P.valid h hb hs.ambient.2 (long_axes hs hb) hf).weighted hs hb W hw
  simpa only [score,Paths.sampled,remainder,avg.sub,mul_sub,Rule.sub] using he

lemma signed (h : Moduli b M) (hb : 100 ≤ b) (hs : Settings I J N U S b)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x ∈ I.sites, 0 ≤ g x ∧ g x ≤ 1)
    (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 4) :
    score I U S W (onBox I f) - a * score I U S W (onBox I g) ≤
      score I U S W (P.surrogate M f) - a * score I U S W (P.surrogate M g) +
        5*exp (-(20*b)) := by
  obtain ⟨_,hh⟩ := abs_le.mp (P.weighted h hb hs hf hw)
  obtain ⟨ht,_⟩ := abs_le.mp (P.weighted h hb hs hg hw)
  linarith only [hh,mul_le_mul_of_nonneg_left ht ha,
    mul_le_mul_of_nonneg_right ha' (exp_pos (-(20*b))).le]

lemma margin (hb : 100 ≤ b) : exp (-(4*b)) + 5*exp (-(20*b)) ≤ exp (-(3*b)) := by
  apply le_trans _ (show 6*exp (-(4*b)) ≤ exp (-(3*b)) from by
    apply (mul_le_mul_of_nonneg_right (show 6 ≤ exp b by
      linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith)
  linarith only [exp_monotone (show -(20*b) ≤ -(4*b) by linarith only [hb])]

theorem replace (h : Moduli b M) (hb : 100 ≤ b) (hs : Settings I J N U S b)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x ∈ I.sites, 0 ≤ g x ∧ g x ≤ 1)
    (hw : ∀ z, 0 ≤ W z ∧ W z ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 4)
    (he : score I U S W (P.surrogate M f) - a * score I U S W (P.surrogate M g) ≤ exp (-(4*b))) :
    score I U S W (onBox I f) - a * score I U S W (onBox I g) ≤ exp (-(3*b)) :=
  (P.signed h hb hs hf hg hw ha ha').trans
    ((add_le_add he le_rfl).trans (margin hb))

end Partition

end DF.Mesh
end FourTerm
