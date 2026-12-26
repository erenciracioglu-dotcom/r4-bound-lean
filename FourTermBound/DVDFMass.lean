module

public import FourTermBound.DVDFMask
public import FourTermBound.DVDFAlmost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}

variable {B : Finset (Pt n)}


def relative (B : Finset (Pt n)) (q : ℕ) (x : Pt n) :=
  (q:ℝ)^n * ((selected B q x).card:ℝ)/B.card

lemma relative_nn (B : Finset (Pt n)) (q : ℕ) (x : Pt n) :
    0 ≤ relative B q x := by unfold relative; positivity

lemma normalize (hq : 0 < q) (B : Finset (Pt n)) (Z : Pt n → ℂ) (x : Pt n) :
    ∑ v ∈ cube n q, tone q v x * coeff B Z (tone q v) =
      (relative B q x:ℂ) * cavg (selected B q x) Z := by
  rw [mask_identity hq,relative,cavg]
  rcases (selected B q x).eq_empty_or_nonempty with he|he
  · simp [he]
  have ht : (((selected B q x).card:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (card_pos.mpr he).ne')
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Nat.cast_pow,
    Complex.ofReal_natCast q,div_mul_div_comm,mul_assoc,mul_comm _ (((selected B q x).card:ℝ):ℂ),
    ← mul_assoc,mul_comm ((q:ℂ)^n) (↑((selected B q x).card:ℝ):ℂ),
    mul_assoc (↑((selected B q x).card:ℝ):ℂ),mul_div_mul_left _ _ ht,mul_div_assoc]

def covers (Λ : Finset (Pt n → ℂ)) (q : ℕ) :=
  ∀ v ∈ cube n q, tone q v ∈ Λ

lemma covers.one (hc : covers Λ q) (hq : 0 < q) : (fun _ => 1) ∈ Λ := by
  rw [← tone_zero q]
  exact hc _ (cube_mem.mpr fun _ => by simp [hq])

lemma Gram.relative_error (h : Gram B Λ δ) (hc : covers Λ q) (hq : 0 < q) (x : Pt n) :
    |relative B q x - 1| ≤ (q:ℝ)^n*δ := by
  have hz : (0:Pt n) ∈ cube n q := cube_mem.mpr fun _ => by simp [hq]
  have hm : (∑ v ∈ cube n q, tone q v x * coeff B (fun _ => 1) (tone q v)) =
      (relative B q x:ℂ) := by
    rw [mask_identity hq,relative,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pow]
    push_cast
    ring
  have hi : (∑ v ∈ cube n q, if v = 0 then (1:ℂ) else 0) = 1 := by simp [hz]
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,← hm]
  conv_lhs => arg 1; rhs; rw [← hi]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => δ) ?_).trans
  · rw [sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow]
  intro v hv
  by_cases ha : v = 0
  · subst v
    simpa only [tone_zero,ite_true,one_mul,h.diag (hc.one hq),sub_self,norm_zero] using h.nonneg
  rw [ite_eq_right ha,sub_zero,norm_mul,(tone_harmonic hq v).unit,one_mul]
  exact h.cross _ (hc.one hq) _ (hc v hv) (Ne.symm (nontrivial hq hv ha))

end DF.Fourier
end FourTerm
