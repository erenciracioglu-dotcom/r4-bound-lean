module

public import FourTermBound.DVDMStrip
public import FourTermBound.DVDMStripPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



lemma Strip.spatial (call : Call p C δ w t I f U)
    {r : Vec I.n} {j : Fin I.n} (c : ℝ) (hr : 1 ≤ 2*(I.n:ℝ)*|r j|) :
    avg I.sites (fun i => mask (B p) r c (normalized I i)) ≤ (8*B p+1)*eta (B p) := by
  have he : exp (B p^30) ≤ I.H j := by
    rw [← le_log_iff_exp_le (by exact_mod_cast I.pos j)]
    exact (pow_le_pow_left₀ (by linarith only [call.forecast.large]) call.B_P 30).trans
      (call.log_side j).le
  rw [refresh j]
  exact avg.bound I.present fun i _ => tick_avg call.dimension hr he i c

theorem Setup.strips (S : Setup p w U m k) (call : Call p C δ w t I f U)
    (hs : U.W.mem S.b) : Strips S := by
  intro r c hr hj
  obtain ⟨j,hj⟩ := hj
  have hb := call.forecast.large
  have hd (i : Pt I.n) (_ : i ∈ I.sites) :
      indicator (S.active i ∧ |height r c (normalized I i)| ≤ eta (B p)) ≤
        indicator (S.active i)*Strip.mask (B p) r c (normalized I i) := by
    by_cases h : S.active i ∧ |height r c (normalized I i)| ≤ eta (B p)
    · rw [Strip.major h.2,indicator,ite_eq_left h,indicator,ite_eq_left h.1,mul_one]
    rw [indicator,ite_eq_right h]
    exact mul_nonneg (indicator_nonneg _) (Strip.cap _ _ _ _).1
  apply (avg.mono hd).trans
  apply (S.spatial call hs (Strip.cap (B p) r c) (Strip.lip hb hr c)).trans
  have hl : siteLoss p ≤ S.μ * eta (B p) := by
    apply (Strip.loss hb S).trans
    apply mul_le_mul_of_nonneg_left _ S.μ_pos.le
    apply exp_monotone
    linarith only [dm_power hb (by decide : 30 ≤ 10^25),dm_long hb]
  apply le_trans _ (Strip.price hb call.capacity S.μ_pos hl)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Strip.spatial call c hj)
      (add_nonneg (mul_pos S.μ_pos (exp_pos _)).le (exp_pos _).le)) le_rfl) (by positivity)

end DT
end FourTerm
