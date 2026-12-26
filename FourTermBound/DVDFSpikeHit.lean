module

public import FourTermBound.DVDFWholePeriod
public import FourTermBound.DVDFRealRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


open DF.Fourier DF.Translate
open scoped ComplexConjugate
variable {Z : Pt n → ℂ} {A : DI.Sample.Path n m} {R : Slopes n m}

lemma same_draw (S : Progressions m) (A : DI.Sample.Path n m) (v : Pt m) (q : ℕ) :
    draw S.step q (reduce q A) v = rems q (A.2 + displacement S A.1 v) := by
  apply (matches_iff _ _ _).mp
  apply (match_rems q A.2).add
  intro i
  simp only [times,displacement,reduce,motion,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Dq,mul_sum,← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← mul_assoc,← mul_sub]
  exact dvd_mul_of_dvd_right (match_rems q (A.1 i) j) _

lemma spike_hit (hq : 0 < q) (S : Progressions m) (A : DI.Sample.Path n m) (z : Pt n) :
    Tensor.mass (row S.step q (reduce q A)) (spike (uniform (cube n q)) (rems q z)) =
      avg (cube m q) (hit q S A z) := by
  rw [row_mass]
  apply avg.congr
  intro v _
  simp only [spike,uniform,rems_mem hq z,true_and,same_draw S A,inv_inv,cube_card,hit]
  simp only [eq_comm (a:=rems q z)]

omit [DecidableEq β] in
lemma System.row_eval (h : System L) (i : β) (B : ℝ) (S : Progressions m)
    (U : Fin n → ℕ) (V : Progressions n) (A : DI.Sample.Path n m) (z : Pt n) :
    (sampler L B U S V).entryAt i ((sampler L B U S V).X z i)
      ((sampler L B U S V).Y A i) + 1 =
      avg (cube m (L i)) (hit (L i) S A z) :=
  ((channel n m S.step (h.pos i)).read (x:=rems (L i) z) (y:=reduce (L i) A)
      (rems_mem (h.pos i) _) (reduce_mem (h.pos i) _)).trans (spike_hit (h.pos i) S A z)

end DF.Residues
end FourTerm
