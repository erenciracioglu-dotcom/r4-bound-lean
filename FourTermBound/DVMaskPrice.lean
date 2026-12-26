module

public import FourTermBound.DVJointRule
public import FourTermBound.DVMarkedMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
open scoped ENNReal
variable {σ κ ι : Type} [Fintype ι] {q : ℕ} [NeZero q]

def rep (u : ι → ZMod q) (i : ι) : ℤ := (u i).val
def negative (q : ℕ) (h : ι → ℤ) (i : ι) : ZMod q := -(h i : ZMod q)

variable (Q : Rule σ) (F : σ → (ι → ZMod q) → κ) (P : κ → Prop)

def priceAt (s : σ) (u : ι → ZMod q) :=
  Q.chargeAt s * (if P (F s u) then 1 else 0) / 4

def testAt (s : σ) (h : ι → ℤ) :=
  ENNReal.ofReal (Q.priceAt F P s (negative q h))

variable [DecidableEq ι]

def meanPrice (s : σ) := ENNReal.ofReal (avg univ (Q.priceAt F P s))

omit [Fintype ι] [DecidableEq ι] in
lemma negative_shift (h : ι → ℤ) (u : ι → ZMod q) :
    negative q (h-rep u) = u + negative q h := by
  funext i
  simp [negative,rep,sub_eq_add_neg]

omit [Fintype ι] [DecidableEq ι] [NeZero q] in
lemma priceAt_nn (s : σ) (u : ι → ZMod q) : 0 ≤ Q.priceAt F P s u := by
  unfold priceAt
  exact div_nonneg (mul_nonneg (Q.charge_nn _) (by split <;> simp)) (by norm_num)

theorem mask_sum (s : σ) (h : ι → ℤ) :
    ∑' u : ι → ZMod q, Q.testAt F P s (h-rep u) =
      (Fintype.card (ι → ZMod q):ℝ≥0∞)*Q.meanPrice F P s := by
  simp only [testAt,negative_shift,meanPrice,tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => Q.priceAt_nn F P s (u+negative q h)),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply congrArg ENNReal.ofReal
  rw [Fintype.sum_equiv (Equiv.addRight (negative q h))
    (fun u => Q.priceAt F P s (u+negative q h)) (Q.priceAt F P s) (fun _ => rfl)]
  rw [avg,card_univ,mul_div_cancel₀ _ (by positivity)]

theorem mean_sum :
    (∑' s, Q.meanPrice F P s).toReal = (Q.joint F).prob P / 4 := by
  have hz (s) (hs : s ∉ Q.nodes) : Q.meanPrice F P s = 0 := by
    simp [meanPrice,avg,priceAt,chargeAt,hs]
  rw [tsum_eq_sum hz,prob,joint_apply]
  unfold meanPrice
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun s _ => avg.nonneg (s:=univ) (fun u _ => Q.priceAt_nn F P s u)),
    ENNReal.toReal_ofReal (sum_nonneg
      (fun s _ => avg.nonneg (s:=univ) (fun u _ => Q.priceAt_nn F P s u)))]
  rw [apply,Finset.sum_div]
  refine sum_congr rfl fun s hs => ?_
  simp only [priceAt,avg,← Finset.sum_div,← mul_sum,chargeAt,ite_eq_left hs]
  ring

end Rule
end FourTerm
