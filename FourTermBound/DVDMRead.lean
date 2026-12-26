module

public import FourTermBound.DVDMContrast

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



open Filter
variable {D : Vec O.a → ℝ}

lemma unscale_avg {α : Type} {s : Finset α} {g h : α → ℝ} {M ε : ℝ} (hp : 0 < M)
    (he : |avg s (fun i => g i/M) - avg s (fun i => h i/M)| ≤ ε) :
    avg s g ≤ avg s h + ε*M := by
  simp only [div_eq_mul_inv,avg.mul_right] at he
  rw [← sub_mul,← div_eq_mul_inv] at he
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ hp).mp (le_trans (le_abs_self _) he))

def moved (S : Setup p w U m k) (i : Pt I.n) (z : Vec d) :=
  arg (S.chart i + z) (chartWidth (B p) w)

lemma signal_change (call : Call p C δ w t I f U)
    (hd : ∀ y, 0 ≤ D y) (hc : ∀ y, D y ≤ contrastCap (B p)) (hl : Lip D (exp (E p)))
    {z : Vec d} (hz : U.W.mem z) :
    avg I.sites (fun i => signal O D (S.localArg i)) ≤
      avg I.sites (fun i => signal O D (moved S i z)) + siteLoss p * contrastCap (B p) := by
  have h := DM.translate call.quality ((signal_window call hd hc hl).smooth call.dm_prices S.b) hz
  have h' (i : Pt I.n) : DM.read (chartWidth (B p) w) S.b (value U.C i + z) = moved S i z := by
    rw [DM.read,moved,S.chart_eq,add_sub_right_comm]
  simp_rw [h',← S.local_eq] at h
  rw [← pow_mul] at h
  exact unscale_avg (zero_lt_one.trans_le (cap_one _)) h

lemma signal_moved (call : Call p C δ w t I f U) (hd : ∀ y, 0 ≤ D y)
    (hl : Lip D (exp (E p))) {z u : Vec d} {y : Vec O.a}
    (hu : Bounded u (1/4)) (hs : ∀ j, ∃ a : ℤ, z j = chartWidth (B p) w * u j + a)
    (hm : Bounded (mat O.E u - y) (exp (-(3*E p)))) (i : Pt I.n) :
    signal O D (moved S i z) ≤
      indicator (S.active i) * D (O.real i + y) + indicator (S.active i) * exp (-(2*E p)) := by
  rw [signal]
  by_cases he : cutoff (moved S i z) = 0
  · rw [he,zero_mul]
    exact add_nonneg (mul_nonneg (indicator_nonneg _) (hd _))
      (mul_nonneg (indicator_nonneg _) (exp_pos _).le)
  obtain ⟨ha,ha'⟩ := return_local call.dm_prices.hv call.dm_prices.small hu hs he
  have hv : S.active i := ha
  rw [indicator,ite_eq_left hv,one_mul,one_mul]
  apply (mul_le_of_le_one_left (hd _) (cutoff_cap _).2).trans
  rw [moved,ha',mat_plus]
  apply sub_le_iff_le_add'.mp
  have ha'' : mat O.E (arg (S.chart i) (chartWidth (B p) w)) = O.real i := rfl
  rw [ha'']
  apply (le_abs_self _).trans
  apply le_trans (hl _ _ _ (exp_pos (-(3*E p))).le (fun j => by
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub];exact hm j))
  rw [← exp_add,exp_le_exp]
  linarith only

end DT
end FourTerm
