module

public import FourTermBound.DVDT
public import FourTermBound.DVFeasible

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DK
variable {I : Box} {d : ℕ} {C : ℕ} {B k γ δ w g : ℝ} {A : Fin d → Quad I.n}

lemma feasible_constant (hB : 0 ≤ B) {r : ℝ} (hr : 0 ≤ r) (x : Pt I.n)
    (he : ∀ y ∈ I.sites, value A y = value A x) :
    exp (-(B^11)) ≤ avg I.sites (returnSite A x r) := by
  apply le_trans (exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hB _)))
  rw [← avg.const I.present 1]
  apply avg.mono
  intro y hy
  have h : bounds (value A x) (value A y) r := by
    rw [he _ hy]
    exact fun i => ⟨0,by simpa using hr⟩
  simp only [returnSite,ite_eq_left h,le_refl]

lemma radius_gap (hb : 100 ≤ B) (hk : B^30 ≤ k) (hd : (d:ℝ) ≤ B)
    (hγ : exp (-B) ≤ γ) (hw : exp (-B) ≤ w) :
    4*d*exp (-k) ≤ γ*w := by
  have he := slack hb hk hd hγ hw
  have h₁ : 4 ≤ exp ((3*B)^11) := by
    linarith only [add_one_le_exp ((3*B)^11),hb,
      le_self_pow₀ (show 1 ≤ 3*B by linarith only [hb]) (by decide : (11:ℕ) ≠ 0)]
  rw [exp_neg ((3*B)^11),← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)] at he
  have hi := mul_le_mul_of_nonneg_left h₁ (margin_pos k d).le
  unfold margin at he hi
  linarith only [he,hi,exp_pos (-k)]

theorem prepare (hc : 100 ≤ C) (ht : Feasible C) : Preparation C := by
  intro B k γ δ w g I f d A h
  have hb : 100 ≤ B := (show (100:ℝ) ≤ C by exact_mod_cast hc).trans h.threshold
  have hl := (le_self_pow₀ (by linarith only [hb] : 1 ≤ B)
    (by decide : (30:ℕ) ≠ 0)).trans h.cost
  have hn := h.count
  rw [Nat.cast_add] at hn
  have hg : 0 ≤ (1-δ)*g :=
    mul_nonneg (by linarith only [h.discHi]) ((exp_pos _).le.trans h.targetLo)
  obtain ⟨J,j,V,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rank_after_discount (hb.trans hl) (hn.trans hl)
    h.long h.size h.bounds hg (discount hc h ht)
  have hr := radius_gap hb h.cost
    (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) I.n] : (d:ℝ) ≤ B) h.gapLo h.width
  refine ⟨J,j,V,h₁,h₂,h₃,h₄,h₅,h₆.relax (fun x hx => (h.bounds _ (j.into _ hx)).1) hg ?_ ?_ le_rfl⟩
  · unfold inner
    linarith only [hr]
  · unfold outer
    linarith only [hr]

end DK

variable {C : ℕ} {c δ : ℝ}

theorem feasible_conditional (hC : 100 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (mass : Feasible C)
    (dj : DJ.Comparison C) (forward : ToDT C c δ) : Claim :=
  dt_conditional hc hc' hδ hδ' (DK.prepare hC mass) dj forward

end FourTerm
