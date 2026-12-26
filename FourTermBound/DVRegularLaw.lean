module

public import FourTermBound.DVPrefactor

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

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

def factorsAt (L : A.Coeff) : Unit ⊕ Unit ⊕ β ⊕ γ → ℝ :=
  Sum.elim (fun _ => gate G L) (Sum.elim (fun _ => prefactor A)
    (Sum.elim (fun i => scaledPaid (A:=A) J.D (H.large.loc i) (H.large.size i) (ticket G L i))
      (atRow J (residualCoords J L))))

lemma factorization (L : A.Coeff) : H.candidate L = ∏ i, H.factorsAt L i := by
  simp only [factorsAt,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    prod_const,card_univ,Fintype.card_unit,pow_one]
  rw [gate,candidate,flat,Lottery.normalPrice]
  split <;> simp

include H call
lemma num_factors : (Fintype.card (Unit ⊕ Unit ⊕ β ⊕ γ):ℝ) ≤ 2*P p := by
  have ht : Fintype.card (Unit ⊕ Unit ⊕ β ⊕ γ) ≤ 2+d := by
    have hh := H.dimensions
    simp only [Sheets,Fintype.card_sum,Fintype.card_unit] at hh ⊢
    omega
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [call.high_P,call.capacity,call.B_P]

include hd

lemma candidate_pair (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r) :
    PairBound (P p^6) r (H.candidate L) (H.candidate L') := by
  rw [H.factorization,H.factorization]
  refine pair_product call (k:=4) (x:=H.factorsAt L) (y:=H.factorsAt L') (H.num_factors call) hr ?_
  rintro (_|_|i|i) <;> simp only [factorsAt,Sum.elim_inl,Sum.elim_inr]
  · exact H.gate_pair call hd hl hr hm
  · exact PairBound.same hr (H.prefactor_cap call)
  · exact H.paid_change call hd hl hr hm i
  exact real_change call (G:=G) hl hr hm i

include hc

theorem regular : DM.Profile H.candidate 2 (P p^6) := by
  have hh (Z) (hz : H.candidate Z ≠ 0) : A.charted Z :=
    H.charted call hc (H.positive call hc (lt_of_le_of_ne (H.candidate_nn call _) (Ne.symm hz)))
  constructor
  · intro Z
    refine ⟨H.candidate_nn call _,?_⟩
    by_cases hz : H.candidate Z = 0
    · rw [hz]; exact (exp_pos _).le
    have hm : DM.congruent 2 Z Z 0 := fun _ _ _ => ⟨0,by simp⟩
    exact (le_abs_self _).trans (H.candidate_pair call hd (hh Z hz) le_rfl hm).left
  intro X Y r hr hm
  by_cases hx : H.candidate X = 0
  · by_cases hy : H.candidate Y = 0
    · rw [hx,hy,sub_self,abs_zero]; positivity
    have hv : DM.congruent 2 Y X r := by
      intro s t k
      obtain ⟨a,ha⟩ := hm s t k
      refine ⟨-a,?_⟩
      rw [Int.cast_neg,← abs_neg]
      convert ha using 2
      ring
    rw [abs_sub_comm]
    exact (H.candidate_pair call hd (hh Y hy) hr hv).change
  exact (H.candidate_pair call hd (hh X hx) hr hm).change

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
