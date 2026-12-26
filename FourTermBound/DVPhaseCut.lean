module

public import FourTermBound.DVModSlow
public import FourTermBound.DVStrideCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing

namespace Stride
variable {I : Box} {g : ℕ} {f : Pt I.n → ℝ} {c : ℝ}

lemma select (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) (ha : c < avg I.sites f) :
    ∃ t : Pt I.n, c < avg (box I g t).sites (f ∘ (cut t hg hh).atPt) := by
  rw [Box.better] at ha
  obtain ⟨r,hr⟩ := positive_part ha (rems g)
  obtain ⟨t,_,ht⟩ := sum_pos_select hr
  have h₁ : rems g t = r := by
    by_contra he
    rw [ite_eq_right he] at ht
    exact lt_irrefl _ ht
  subst r
  let s : Pt I.n → ℝ := fun i => if rems g i = rems g t then f i-c else 0
  have hs : 0 < avg I.sites s := by
    apply (avg.pos_iff I.present).mpr
    apply lt_of_lt_of_eq hr
    apply sum_congr rfl
    intro x _
    by_cases he : rems g x = rems g t <;> simp only [s,he,ite_true,ite_false]
  have h₂ : ∀ x ∈ I.sites, ¬ Matches g x t → s x ≤ 0 := by
    intro x _ hx
    rw [matches_iff] at hx
    simp only [s,ite_eq_right hx,le_refl]
  have h₃ := preserve t hg hh le_rfl h₂ hs
  rw [avg.pos_iff (box I g t).present] at h₃
  refine ⟨t,((box I g t).better _ _).mpr (lt_of_lt_of_eq h₃ ?_)⟩
  refine sum_congr rfl fun i _ => ?_
  exact ite_eq_left ((matches_iff _ _ _).mp (residue t hg hh i))

end Stride

namespace DK
variable {I : Box} {p : ℕ} {Q : Quad I.n} {A : Fin I.n → Pt I.n}
    {R ε c : ℝ} {q : ℤ} {f : Pt I.n → ℝ}

def scaled {J : Box} (l : Cut J I) (Q : Quad I.n) (q : ℤ) : Pt J.n →+ ℝ where
  toFun x := linearForm Q.l (l.lin x) / q
  map_zero' := by simp
  map_add' _ _ := by simp [add_div]

lemma scaled_diff {J : Box} (l : Cut J I) (Q : Quad I.n) (q : ℤ) (x y : Pt J.n) :
    (linearForm Q.l (l.atPt x) - linearForm Q.l (l.atPt y)) / q =
      scaled l Q q x - scaled l Q q y := by
  simp only [scaled,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Cut.atPt,map_add,
    add_sub_add_left_eq_sub,sub_div]

theorem phase_cut (h : Approx I Q R p A) (hq : q ≠ 0) (hh : ∀ i, p*q.natAbs ≤ I.H i)
    (hε : 0 < ε) (he : ε ≤ 1/10) (hc : 0 ≤ c)
    (hf : ∀ x ∈ I.sites, f x ≤ 1) (ht : c + 2*ε*I.n < avg I.sites f) :
    ∃ (J : Box) (j : Cut J I) (y : Pt I.n),
      J.n ≤ I.n+1 ∧ I.volume - I.n*log (2*((p*q.natAbs:ℕ):ℝ)) - shiftLoss (I.n+1) ε ≤ J.volume ∧
      c < avg J.sites (f ∘ j.atPt) ∧
      ∀ x ∈ J.sites, ∃ z : ℤ, |(Q.eval (j.atPt x) - Q.eval y)/q-z| ≤ phError I.n R ε := by
  have hg := Nat.mul_pos h.pos (Int.natAbs_pos.mpr hq)
  obtain ⟨t,ht'⟩ := Stride.select hg hh ht
  let L := Stride.box I (p*q.natAbs) t
  let l : Cut L I := Stride.cut t hg hh
  let F := fun _ : Fin 1 => scaled l Q q
  obtain ⟨J,j,b,hj,hs⟩ := linear_cut L F hε he (f ∘ l.atPt) zero_le_one hc
    (fun x hx => hf _ (l.into _ hx)) (by rw [mul_one]; exact ht')
  refine ⟨J,l.comp j,l.atPt j.base,hj.dim,
    (sub_le_sub (Stride.loss t hg hh) le_rfl).trans hj.volume,?_,?_⟩
  · simpa only [Function.comp_def,Cut.comp_at] using hs
  · intro x hx
    rw [Cut.comp_at]
    apply h.mod_change (x:=l.atPt (j.atPt x)) (y:=l.atPt j.base) hq (l.into _ (j.into _ hx)) (l.into _ hj.centered)
      (Stride.displacement t hg hh hε.le (hj.displacement x hx))
    · rw [matches_iff]
      exact ((matches_iff _ _ _).mp (Stride.residue t hg hh _)).trans
        ((matches_iff _ _ _).mp (Stride.residue t hg hh _)).symm
    · refine ⟨b x 0,?_⟩
      rw [scaled_diff]
      exact hj.approx x hx 0

end DK
end FourTerm
