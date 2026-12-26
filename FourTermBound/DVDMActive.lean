module

public import FourTermBound.DVDMPrice
public import FourTermBound.DVProducts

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



def siteLoss (p : ℕ) := exp (-(E p^6))

lemma Setup.chart_eq (S : Setup p w U m k) (i : Pt I.n) :
    S.chart i = value U.C i - S.b := by
  funext j
  simp [Setup.chart,chartPolys,value]

lemma Setup.local_eq (S : Setup p w U m k) (i : Pt I.n) :
    S.localArg i = DM.read (chartWidth (B p) w) S.b (value U.C i) := by
  rw [Setup.localArg,S.chart_eq]
  rfl

lemma kernel_sub {W : Kernel d} {x y : Vec d} (hx : W.mem x) (hy : W.mem y) : W.mem (x-y) := by
  intro i
  simpa only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib] using
    sub_eq_zero.mpr ((hx i).trans (hy i).symm)

lemma cutoff_window (call : Call p C δ w t I f U) :
    DM.Window (cutoff (d:=d)) (measureLip p) := by
  refine ⟨cutoff_cap,fun x h j => (cutoff_stop h j).trans (by norm_num),?_⟩
  intro x y r hr hx
  have hh : (d:ℝ)*4 ≤ measureLip p := by
    rw [measureLip]
    linarith only [add_one_le_exp (5*E p),call.capacity,dm_size call.forecast.large,
      call.forecast.large]
  exact (cutoff_lip x y r hr hx).trans (mul_le_mul_of_nonneg_right hh hr)

lemma Setup.cutoff_cap (S : Setup p w U m k) (hv : 0 < chartWidth (B p) w)
    (i : Pt I.n) : cutoff (S.localArg i) ≤ indicator (S.active i) := by
  by_cases hx : cutoff (S.localArg i) = 0
  · rw [hx];exact indicator_nonneg _
  have ha : S.active i := by
    intro j
    have hj := cutoff_stop hx j
    rw [Setup.localArg,arg,abs_div,abs_of_pos hv,div_le_iff₀ hv] at hj
    linarith only [hj,hv]
  rw [indicator,ite_eq_left ha]
  exact (DT.cutoff_cap _).2

lemma Setup.cutoff_shift (S : Setup p w U m k) (call : Call p C δ w t I f U)
    (hs : U.W.mem S.b) {c : Vec d} (hc : U.W.mem c) :
    avg I.sites (fun i => cutoff (DM.read (chartWidth (B p) w) c (value U.C i))) ≤
      S.μ*exp (B p^5) + siteLoss p := by
  have ht := DM.translate call.quality ((cutoff_window call).smooth call.dm_prices c)
    (kernel_sub hc hs)
  have he (i : Pt I.n) : DM.read (chartWidth (B p) w) c (value U.C i + (c-S.b)) =
      S.localArg i := by
    rw [S.local_eq,DM.read,DM.read,show value U.C i + (c-S.b) - c = value U.C i - S.b by abel]
  simp_rw [he] at ht
  rw [← pow_mul] at ht
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) ht)).trans
    (add_le_add ((avg.mono (fun i _ => S.cutoff_cap call.dm_prices.hv i)).trans S.upper) le_rfl)

end DT
end FourTerm
