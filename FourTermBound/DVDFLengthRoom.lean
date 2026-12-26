module

public import FourTermBound.DVDFLiftCubes
public import FourTermBound.DVDFSlopesNear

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


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

variable {H k : ℕ} {ε : ℝ}

structure Wide (n m : ℕ) (U : Fin n → ℕ) (V : Progressions n) (B : ℝ) : Prop where
  large : 1000 ≤ B
  dim : 3400*(n:ℝ) ≤ B
  params : m = 32
  root : ∀ i, exp (B^22) ≤ V.len i
  slope : ∀ i, exp (B^22) ≤ U i

lemma width_cost (hb : 100 ≤ b) : 3400*b ≤ scalarCost b := by
  apply le_trans _ (cost_low hb)
  apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ b by linarith only [hb])
    (by decide : (3:ℕ) ≤ 200000))
  nlinarith only [hb,mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

lemma wide (hr : Ranges I J N A b) (h : Settings I J N A T (scalarCost b))
    (hv : Physical I b W) : Wide I.n J.n A W (scalarCost b) := by
  have hb := hr.large
  have hp := cost_grows hb
  have hs : scalarCost b^22 ≤ log N :=
    (pow_le_pow_right₀ (by linarith only [hb,hp]) (by decide : (22:ℕ) ≤ 23)).trans h.short
  have hn : 0 < (N:ℝ) := by exact_mod_cast hr.toSides.nonzero
  have hd := width_cost hb
  refine ⟨by linarith only [hb,hd],by linarith only [hd,hr.dim_bound],h.dim,?_,?_⟩
  · intro i
    have he : refScale b^10 ≤ log N := by
      apply le_trans _ hs
      apply le_trans _ (pow_le_pow_left₀ (by positivity) (cost_low hb) 22)
      rw [refScale,← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)
    apply le_trans _ (hv.length i)
    have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hi.ne' (exp_pos _).ne',log_exp]
    linarith only [hs,he,hr.old i,large_log hr,hb]
  intro i
  apply le_trans _ (many_choices hr i)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_pow,log_exp,Nat.cast_ofNat]
  linarith only [hs,large_log hr,hb]

lemma Wide.lower (h : Wide n m U V B) : 100 ≤ B := by linarith only [h.large]

lemma Wide.ambient (h : Wide n m U V B) : (n:ℝ) ≤ B := by
  linarith only [h.dim,Nat.cast_nonneg (α:=ℝ) n]


end DF.Residues
end FourTerm
