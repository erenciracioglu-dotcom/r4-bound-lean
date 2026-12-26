module

public import FourTermBound.DVJointPrice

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

open MeasureTheory CX
variable {q : ℕ}

open DS

open LiftLaw LiftLaw.ScalarWeight
variable (h : RealSize p A.a) {Q : Rule (Drawn A)} {g : Pt I.n → ℂ}

namespace Segment

def scalar (h : RealSize p A.a) (J : Segment A b) (R : Drawn A) (x : Pt I.n) : ℂ :=
  J.weight R h x

def OnTwists (h : RealSize p A.a) (Q : Rule (Drawn A)) (b : ℝ) :=
  ∀ R ∈ Q.nodes, R.Good → ∀ J : Segment A b, Direct R J.V b (J.scalar h R)

def ScalarBound (h : RealSize p A.a) (Q : Rule (Drawn A)) (b : ℝ) :=
  ∀ g : Pt I.n → ℂ, (∀ x ∈ I.sites, ‖g x‖ ≤ 1) →
  ∃ u : Drawn A → ℝ, Q.apply u ≤ exp (-(b^2)) ∧ ∀ R ∈ Q.nodes,
    0 ≤ u R ∧ (R.Good → ∀ J : Segment A b,
      ‖sampleMean R J.V g - siteMean I (J.scalar h R) g‖ ≤ u R)

def Off (h : RealSize p A.a) (b : ℝ) (g : Pt I.n → ℂ) (R : Drawn A) :=
  R.Good ∧ ∃ J : Segment A b, exp (-b) < ‖sampleMean R J.V g - siteMean I (J.scalar h R) g‖

theorem ScalarBound.bad (hd : ScalarBound h Q b) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    Q.prob (Off h b g) ≤ exp (b-b^2) := by
  obtain ⟨u,hu,hr⟩ := hd g hg
  apply le_of_mul_le_mul_left _ (exp_pos (-b))
  rw [← exp_add,show -b+(b-b^2) = -(b^2) by ring,Rule.prob,← Rule.mul]
  apply le_trans _ hu
  apply Q.mono
  intro R hR
  split
  next he =>
    obtain ⟨hh,J,hJ⟩ := he
    rw [mul_one]
    exact hJ.le.trans ((hr R hR).2 hh J)
  rw [mul_zero]
  exact (hr R hR).1

theorem ScalarBound.menu (hd : ScalarBound h Q b) (hb : 100 ≤ b)
    (F : Finset (Pt I.n → ℂ)) (hf : ∀ g ∈ F, ∀ x ∈ I.sites, ‖g x‖ ≤ 1)
    (hs : (F.card:ℝ) ≤ exp b) :
    Q.prob (fun R => ∃ g ∈ F, Off h b g R) ≤ exp (-(b^2)/2) := by
  apply (Rule.union_bound (Off h b) (fun _ _ he => he)).trans
  apply (sum_le_sum (fun g hg => hd.bad h (hf g hg))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [hb]

end Segment
end DN
end FourTerm
