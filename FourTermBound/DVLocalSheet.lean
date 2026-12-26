module

public import FourTermBound.DVChartReadings

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (a' : Axis A → ℤ) (v : Vec d)

variable (R : Pt A.a → Vec A.a → ℝ)

variable (hd : H.Rows) (ha : H.Aligned) {v v' : Vec d}

include call

lemma near_move (hv : ∀ k, |v k - near v k| ≤ chartWidth (B p) w / 10)
    (hr : 0 ≤ r) (hr' : exp (P p^2)*r < 1) (hm : DM.closeMod q v v' r) :
    Matches q (near v) (near v') ∧
    ∀ k, |(v-lift (near v)) k - (v'-lift (near v')) k| ≤ r := by
  have h₀ : (4:ℝ) ≤ exp (P p^2) := by
    nlinarith only [call.high_P,add_one_le_exp (P p^2)]
  have h₁ := (mul_le_mul_of_nonneg_right h₀ hr).trans_lt hr'
  have h (k) : (q:ℤ) ∣ near v k - near v' k ∧
      |(v-lift (near v)) k - (v'-lift (near v')) k| ≤ r := by
    obtain ⟨m,he⟩ := hm k
    have hh : near v' k = near v k - q*m := by
      apply nearest_eq
      push_cast
      have hz : v' k - ((near v k:ℝ)-q*m) =
          (v k-near v k) - (v k-v' k-q*m) := by ring
      rw [hz]
      exact (abs_sub _ _).trans_lt ((add_le_add (hv k) he).trans_lt
        (by linarith only [h₁,call.dm_prices.small]))
    constructor
    · rw [hh,sub_sub_cancel]
      exact dvd_mul_right _ _
    simp only [Pi.sub_apply,lift,hh,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    convert he using 2
    ring
  exact ⟨fun k => (h k).1,fun k => (h k).2⟩

lemma error_price (hr : 0 ≤ r) : r ≤ chartWidth (B p) w * (exp (8*P p)*r) := by
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hr
  rw [mul_comm]
  exact (by norm_num : (1:ℝ) ≤ 4).trans ((div_le_iff₀ call.dm_prices.hv).mp (chart_rate call))

include hd

lemma fixed_digits (hv : U.W.mem v) (hv' : U.W.mem v')
    (hr : 0 ≤ r) (hr' : exp (P p^2)*r < 1)
    (he : ∀ k, |(v-lift (near v)) k - (v'-lift (near v')) k| ≤ r) (i : Fin A.o ⊕ Axis A) :
    G.code.digit (near v) (.inr i) = G.code.digit (near v') (.inr i) := by
  by_contra hn
  apply hr'.not_ge
  apply jump_cost call hr ((H.small_digit call i).trans
    (exp_monotone (by linarith only [call.high_P]))) hn
  rw [H.digit_read hd hv,H.digit_read hd hv',neg_sub_neg,abs_sub_comm]
  simp only [rowValue,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum (s:=univ) fun k _ =>
    mul_le_mul_of_nonneg_left ((he k).trans (error_price call hr))
      (abs_nonneg (G.code.sheet (.inr i) k:ℝ))).trans
  rw [← sum_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hd.size (.inr i)) (by positivity)).trans
  rw [mul_assoc,← mul_assoc (exp _),← exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_monotone (by linarith only [call.power_P (by decide : 6 ≤ 10^25),call.high_P]))
    hr) (H.digit_nn _)

include ha in
lemma rect_near (hv : U.W.mem v) (hv' : U.W.mem v')
    (hr : 0 ≤ r) (he : ∀ k, |(v-lift (near v)) k - (v'-lift (near v')) k| ≤ r)
    (i : Fin A.a) : |H.realPart v i-H.realPart v' i| ≤ exp (10*P p)*r := by
  rw [H.real_read call hd ha hv,H.real_read call hd ha hv']
  apply le_trans (A.norm i _ _ _ (mul_nonneg (exp_pos (8*P p)).le hr) ?_)
  · rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_monotone (by
      linarith only [call.power_P (by decide : 10 ≤ 10^25),call.high_P])) hr
  intro k
  rw [arg,arg,← sub_div,abs_div,abs_of_pos call.dm_prices.hv,div_le_iff₀ call.dm_prices.hv,
    mul_comm _ (chartWidth (B p) w)]
  exact (he k).trans (error_price call hr)
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
