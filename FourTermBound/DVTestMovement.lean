module

public import FourTermBound.DVChartTest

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

variable {F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ}

variable {a'} (hf : H.SectionTest q a' F)
  {x x' : Pt I.n} {Y₁ Y₂ : Vec I.n}
include call hd ha hf

lemma move_from_nonzero (hv : U.W.mem v) (hv' : U.W.mem v') (hr : 0 ≤ r)
    (hr' : exp (P p^2)*r < 1) (hx : Matches q x x')
    (hy : ∀ i, |Y₁ i-Y₂ i| ≤ r) (hm : DM.closeMod q v v' r)
    (hn : H.observed a' F x Y₁ v ≠ 0) :
    |H.observed a' F x Y₁ v-H.observed a' F x' Y₂ v'| ≤ exp (P p^3)*r := by
  have h₀ : marked G a' v := by
    by_contra he
    exact hn (by simp [observed,packet,he])
  have h₁ : F x Y₁ (H.modPart v) (H.realPart v) ≠ 0 := by
    intro he
    exact hn (by simp [observed,packet,he])
  have hh := H.packet_inner (hf.small x Y₁) hv h₀ h₁
  obtain ⟨hz,he⟩ := near_move call hh hr hr' hm
  have h₀' : marked G a' v' := by
    funext i
    rcases i with i|i
    · rfl
    rw [← H.fixed_digits call hd hv hv' hr hr' he]
    exact congrFun h₀ (.inr i)
  have hw : Matches q (H.modPart v) (H.modPart v') := by
    rw [H.deck_read,H.deck_read]
    exact hz.linear A.deck
  rw [observed,observed,packet,packet,ite_eq_left h₀,ite_eq_left h₀',← mul_sub,abs_mul]
  apply le_trans _ (packet_diff_price call hr)
  apply mul_le_mul (H.packet_cost call) _ (abs_nonneg _) (exp_pos _).le
  rw [(hf.fiber x Y₁).period _ _ hw]
  exact (abs_sub_le _ (F x Y₁ (H.modPart v') (H.realPart v')) _).trans
    (add_le_add ((hf.fiber x Y₁).lip _ _ _ _ (by positivity)
      (H.rect_near call hd ha hv hv' hr he)) (hf.move x x' Y₁ Y₂ r hx hr hy _ _))

theorem observed_joint : DM.Joint U.W q (P p^8) (H.observed a' F) := by
  have hi (l : ℕ) (hl : l ≤ 8) : exp (P p^l) ≤ exp (P p^8) :=
    exp_monotone (pow_le_pow_right₀ (by linarith only [call.high_P]) hl)
  constructor
  · exact fun x Y v _ => (H.observed_cap call hf x Y v).trans (hi _ (by decide))
  intro x x' y y' z z' r hz hz' hr hx hy hm
  by_cases ht : 1 ≤ exp (P p^2)*r
  · have he := jump_bound call hr (H.observed_cap call hf x y z)
      (H.observed_cap call hf x' y' z') (fun _ => ht)
    exact he.change.trans (mul_le_mul_of_nonneg_right (hi _ (by decide)) hr)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hi 3 (by decide)) hr)
  by_cases hn : H.observed a' F x y z ≠ 0
  · exact H.move_from_nonzero call hd ha hf hz hz' hr (lt_of_not_ge ht) hx hy hm hn
  by_cases hn' : H.observed a' F x' y' z' ≠ 0
  · rw [abs_sub_comm]
    apply H.move_from_nonzero call hd ha hf hz' hz hr (lt_of_not_ge ht) hx.symm
      (fun i => by rw [abs_sub_comm]; exact hy i) _ hn'
    intro i
    obtain ⟨k,hk⟩ := hm i
    exact ⟨-k,by rw [Int.cast_neg,show z' i-z i-q*(-(k:ℝ)) = -(z i-z' i-q*k) by ring,abs_neg]; exact hk⟩
  rw [not_ne_iff.mp hn,not_ne_iff.mp hn',sub_self,abs_zero]
  positivity
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
