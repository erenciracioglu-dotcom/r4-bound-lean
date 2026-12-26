module

public import FourTermBound.DVDMLift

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

def contrastCap (x : ℝ) := 2*exp (x^12)

lemma cap_one (x : ℝ) : 1 ≤ contrastCap x := by
  unfold contrastCap
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp (by positivity))

def signal (O : Outputs S) (D : Vec O.a → ℝ) (x : Vec d) :=
  cutoff x * D (mat O.E x)

lemma contrast_lip_price (hb : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) :
    d*4 + exp (E p)*exp (B p^10) ≤ measureLip p := by
  have he := dm_long hb
  have he' := dm_size hb
  have h₁ : d*4 ≤ exp (2*E p) := by
    have ha : 4 ≤ exp (E p) := by linarith only [add_one_le_exp (E p),he]
    rw [two_mul,exp_add]
    exact mul_le_mul (by linarith only [hd,he',add_one_le_exp (E p)]) ha (by norm_num)
      (exp_pos _).le
  have h₂ : exp (E p)*exp (B p^10) ≤ exp (2*E p) := by
    rw [← exp_add,exp_le_exp]
    linarith only [dm_power hb (by decide : 10 ≤ 10^25)]
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul,measureLip]
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [he]

lemma signal_window (call : Call p C δ w t I f U)
    (hd : ∀ y, 0 ≤ D y) (hc : ∀ y, D y ≤ contrastCap (B p)) (hl : Lip D (exp (E p))) :
    DM.Window (fun x => signal O D x / contrastCap (B p)) (measureLip p) := by
  have hp := zero_lt_one.trans_le (cap_one (B p))
  let G (x : Vec d) := D (mat O.E x)/contrastCap (B p)
  have hg (x : Vec d) : 0 ≤ G x ∧ G x ≤ 1 :=
    ⟨div_nonneg (hd _) hp.le,(div_le_one hp).mpr (hc _)⟩
  simp only [signal,mul_div_assoc]
  refine ⟨fun x => ⟨mul_nonneg (cutoff_cap _).1 (hg x).1,
    (mul_le_of_le_one_right (cutoff_cap _).1 (hg x).2).trans (cutoff_cap _).2⟩,
    fun _ h j => (cutoff_stop (left_ne_zero_of_mul h) j).trans (by norm_num),?_⟩
  intro x y r hr he
  apply (DM.product_diff (cutoff_cap _) (hg x)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (contrast_lip_price call.forecast.large call.capacity) hr)
  rw [add_mul,mul_assoc (exp (E p))]
  apply add_le_add (cutoff_lip x y r hr he)
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) (cap_one _)).trans
    (hl _ _ _ (by positivity) (fun j => O.norm j x y r hr he))

end DT
end FourTerm
