module

public import FourTermBound.DVDFTravelFee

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

variable {P : Mesh.Partition I b} {A : Slopes I.n J.n} {j : Pt J.n}
variable (hb : 100 ≤ b)
include hb


lemma step_mean (hs : Settings I J N U S b) {H : Pt J.n → ℝ}
    (hH : ∀ t, |H t| ≤ exp (b^20)*4) :
    avg S.support H ≤ avg S.support (fun t =>
      avg (window b J.n).support (fun j => H (t + Dq S j))) + exp (-(10*b)) := by
  have hn : (J.n:ℝ) ≤ b := by rw [hs.dim,Nat.cast_ofNat]; linarith only [hb]
  rw [avg.commute S.support]
  have ht := (window b J.n).present
  rw [← avg.const ht (exp (-(10*b))),← avg.add,← avg.const ht (avg S.support H)]
  apply avg.mono
  intro j hj
  apply le_trans _ (add_le_add le_rfl (fee hb hn))
  exact shift (exp_pos _).le (small hb) (window_fits hb hs hj) (by positivity)
    (fun t => (le_abs_self _).trans (hH t)) (fun t => (neg_le_abs _).trans (hH _))
    (fun _ => rfl)

lemma cell_mean (h : Moduli b M) (hs : Settings I J N U S b) (P : Mesh.Partition I b)
    (X : Pt I.n) (hA : A ∈ choices J.n U) {E : Pt I.n → ℝ}
    (hE : ∀ x, 0 ≤ E x ∧ E x ≤ 1) (hf : ∀ x ∈ I.sites, |f x| ≤ 4) :
    avg (window b J.n).support (fun j => avg (P.block X).support (fun x =>
      E (x-displacement S A j)*approx (P.block X).support M f x)) ≤
      avg (P.block X).support (fun x => E x*kept (P.block X).support M f S A x)
        + 2*exp (-(10*b)) := by
  have hn := hs.ambient.2
  have hm : (J.n:ℝ) ≤ b := by rw [hs.dim,Nat.cast_ofNat]; linarith only [hb]
  have hh : ∀ x ∈ (P.block X).support, |f x| ≤ 4 := fun x hx => hf _ (P.subset _ hx)
  have ha := restrict_top h (P.block X).present hh (by norm_num) S A E hE
    (show 0 ≤ precision b from (exp_pos _).le) (small hb) (R:=window b J.n) rfl (full hb)
  have hw := (window b J.n).present
  have hu (j) (hj : j ∈ (window b J.n).support) :=
    site_shift (ε:=precision b) (C:=P.block X) (y:=displacement S A j) (exp_pos _).le (small hb)
      (show (P.block X).step = 1 from rfl)
      (fun i => (motion_cost hb hs hj hA i).trans
        (mul_le_mul_of_nonneg_left (P.side X i).1 (exp_pos _).le))
      (show (0:ℝ) ≤ exp (b^20)*4 by positivity)
      hE (fun x => full_cap h hb hn (P.block X).present hh x (by norm_num))
  apply (avg.mono hu).trans
  rw [avg.add,avg.const hw]
  linarith only [ha,fee hb hn,test_cost hb h hn hm]

end DF.Translate
end FourTerm
