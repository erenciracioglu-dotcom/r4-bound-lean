module

public import FourTermBound.DVDFLengthRoom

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

def drift (B : ℝ) := exp (-(B^20))

lemma drift_small (hb : 1000 ≤ B) : drift B ≤ 1/10 := by
  rw [drift,exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  linarith only [hb,add_one_le_exp (B^20),
    show B ≤ B^20 from le_self_pow₀ (by linarith only [hb]) (by decide)]

omit [Fintype β] [DecidableEq β] in
lemma Family.many (h : Family L B) (hb : 1000 ≤ B) (hk : t.card ≤ 3*⌊B^17⌋₊) :
    (period L t:ℝ) ≤ exp (B^19) := by
  apply (h.bound _).trans
  rw [exp_le_exp]
  have hh : (t.card:ℝ) ≤ 3*B^17 := by
    apply (Nat.cast_le.mpr hk).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 101*B by positivity),
    mul_le_mul_of_nonneg_right (show 303 ≤ B by linarith only [hb]) (show 0 ≤ B^18 by positivity)]

lemma small_motion (hb : 1000 ≤ B) (hh : exp (B^22) ≤ H) (hq : (q:ℝ) ≤ exp (B^19))
    (hx : x ∈ cube n q) (i : Fin n) : |(x i:ℝ)| ≤ drift B * H := by
  obtain ⟨h1,h2⟩ := cube_mem.mp hx i
  rw [abs_of_nonneg (by exact_mod_cast h1 : 0 ≤ (x i:ℝ))]
  apply (show (x i:ℝ) ≤ q from by exact_mod_cast h2.le).trans
  apply hq.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  have he := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (19:ℕ) ≤ 20)
  have hg := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb]) (by decide : (21:ℕ) ≤ 22)
  linarith only [he,hg,mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith only [hb])
    (show 0 ≤ B^20 by positivity)]

lemma drift_total (h : Wide n m U V B) :
    4*drift B*((n:ℝ)*m)+4*drift B*n ≤ exp (-(3*B^19)) := by
  have hb := h.large
  rw [h.params,Nat.cast_ofNat]
  have hh : 132*(n:ℝ) ≤ exp B := by linarith only [h.dim,add_one_le_exp B,Nat.cast_nonneg (α:=ℝ) n]
  apply le_trans _ (show exp B*drift B ≤ exp (-(3*B^19)) from by
    rw [drift,← exp_add,exp_le_exp]
    linarith only [show B ≤ B^19 from le_self_pow₀ (by linarith only [hb]) (by decide),
      mul_le_mul_of_nonneg_right (show 4 ≤ B by linarith only [hb]) (show 0 ≤ B^19 by positivity)])
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ drift B from (exp_pos _).le)]


end DF.Residues
end FourTerm
