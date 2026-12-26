module

public import FourTermBound.DVAnyWeight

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

namespace LiftLaw.ScalarWeight

variable {Q : Rule (Drawn A)} {g : Pt I.n → ℂ}

def Failure (b : ℝ) (g : Pt I.n → ℂ) (R : Drawn A) :=
  ∃ V, DI.Slice b A.box V ∧ ∃ K, Approx A b K ∧ Direct R V b K ∧
    exp (-b) < ‖sampleMean R V g - siteMean I K g‖

theorem Compares.bad (h : Compares Q b) (hg : ∀ x ∈ I.sites, ‖g x‖ ≤ 1) :
    Q.prob (Failure (A:=A) b g) ≤ exp (b-b^2) := by
  obtain ⟨u,hu,hv⟩ := h g hg
  apply le_of_mul_le_mul_left _ (exp_pos (-b))
  rw [← exp_add,show -b+(b-b^2) = -(b^2) by ring,Rule.prob,← Rule.mul]
  apply le_trans _ hu
  apply Q.mono
  intro R hR
  split
  next he =>
    obtain ⟨V,hV,K,hk,hd,hx⟩ := he
    rw [mul_one]
    exact hx.le.trans ((hv R hR).2 V hV K hk hd)
  rw [mul_zero]
  exact (hv R hR).1

theorem Compares.menu (h : Compares Q b) (hb : 100 ≤ b) (F : Finset (Pt I.n → ℂ))
    (hf : ∀ g ∈ F, ∀ x ∈ I.sites, ‖g x‖ ≤ 1) (hs : (F.card:ℝ) ≤ exp b) :
    Q.prob (fun R => ∃ g ∈ F, Failure b g R) ≤ exp (-(b^2)/2) := by
  apply (Rule.union_bound (Failure b) (fun _ _ he => he)).trans
  apply (sum_le_sum (fun g hg => h.bad (hf g hg))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [hb]

theorem reliable {R : Drawn A} {F : Finset (Pt I.n → ℂ)}
    (h : ¬ ∃ g ∈ F, Failure b g R) (hg : g ∈ F) {V : Progressions A.total}
    (hv : DI.Slice b A.box V) {K : Pt I.n → ℂ} (hk : Approx A b K) (hd : Direct R V b K) :
    ‖sampleMean R V g - siteMean I K g‖ ≤ exp (-b) :=
  le_of_not_gt fun hx => h ⟨g,hg,V,hv,K,hk,hd,hx⟩

end LiftLaw.ScalarWeight
end DN
end FourTerm
