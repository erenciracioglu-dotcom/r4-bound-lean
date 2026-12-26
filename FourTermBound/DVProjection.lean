module

public import FourTermBound.DVPhaseCut
public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {I J : Box} {n d : ℕ} {P Q : Fin d → Quad n} {u : Pt n} {w w' t t' g r : ℝ}

lemma Near.move (h : Near P u w) (hc : bounds (value P u) (value Q u) r)
    (hr : w+r ≤ w') : Near Q u w' := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := hc i
  refine ⟨a-b,?_⟩
  simp only [value] at hb
  rw [Int.cast_sub,show (Q i).eval u - (a-b:ℝ) =
    ((P i).eval u-a) - ((P i).eval u-(Q i).eval u-b) by ring]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans hr)

lemma reward_move {f : Pt n → ℝ} (hf : 0 ≤ f u) (hg : 0 ≤ g)
    (hc : bounds (value P u) (value Q u) r) (hw : w+r ≤ w') (ht : t'+r ≤ t) :
    reward f P w t g u ≤ reward f Q w' t' g u := by
  apply sub_le_sub
  · by_cases h : Near P u w
    · rw [ite_eq_left h,ite_eq_left (h.move hc hw)]
    · rw [ite_eq_right h]
      split <;> first | exact hf | exact le_rfl
  · by_cases h : Near Q u t'
    · have he := h.move (P:=Q) (Q:=P) (fun i => (hc i).symm) ht
      rw [ite_eq_left h,ite_eq_left he]
    · rw [ite_eq_right h]
      split <;> first | exact hg | exact le_rfl

namespace DK

variable {S T : Frame d} {b v : Pt d} {q : ℤ} {k ε : ℝ}

structure Supported (S : Frame d) (U : Fiber I d) (k : ℝ) : Prop where
  space : U.W = S.space
  good : S.good k
  inside : ∀ x, S.space.mem (value U.C x)

variable {U : Fiber I d}

lemma Supported.start (C : Fin d → Quad I.n) (hk : 0 ≤ k) :
    Supported (Frame.start d) (Fiber.full I C) k := by
  refine ⟨?_,Frame.start_good hk,?_⟩
  · simp [Frame.space,Frame.start,Fiber.full,Pi.zero_def]
  · intro x
    rw [Frame.mem]
    simp [Frame.start]

lemma Supported.stop (h : Supported S U k) (hn : ¬Ranked U (exp k)) :
    ∃ b, smallRow b (exp k) ∧ (∃ z, S.space.mem z ∧ rowValue b z ≠ 0) ∧ U.slow b (exp k) := by
  by_contra! he
  refine hn ⟨?_,?_,?_⟩
  · rw [h.space]
    exact Frame.height h.good
  · rw [h.space]
    exact h.inside
  · rw [h.space]
    exact he

lemma project_quad (C : Fin d → Quad I.n) (j : Cut J I) (v : Pt d) (q : ℤ) (b : Pt d) :
    ∃ A : Fin d → Quad J.n, ∀ x, value A x = project v q b (value C (j.atPt x)) := by
  have h (i : Fin d) : Quadratic (fun x => project v q b (value C (j.atPt x)) i) := by
    have hh := ((C i).compose j).add (((combine C b).compose j).mul_left (-(v i:ℝ)/q))
    simpa only [project,value,combine_eval,rowValue,neg_div,neg_mul,sub_eq_add_neg] using hh
  choose A ha using h
  exact ⟨A,fun x => funext fun i => ha i x⟩

lemma Reduction.restrict (h : Reduction S T b v q k) (hU : Supported S U k)
    (j : Cut J I) (y : Pt I.n)
    (hclose : ∀ x ∈ J.sites, ∃ z : ℤ,
      |((combine U.C b).eval (j.atPt x)-(combine U.C b).eval y)/q-z| ≤ ε) :
    ∃ V : Fiber J d, Supported T V k ∧ ∀ x ∈ J.sites,
      bounds (value (pullList U.centered j) x) (value V.centered x) (exp (2*k^2)*ε) := by
  obtain ⟨A,ha⟩ := project_quad U.C j v q b
  let D := fun i => U.ctr i - (v i:ℝ)/q * (combine U.C b).eval y
  refine ⟨⟨T.space,A,D⟩,⟨rfl,h.good,fun x => by rw [ha]; exact h.maps _ (hU.inside _)⟩,?_⟩
  intro x hx i
  obtain ⟨z,hz⟩ := mod_mul (hclose x hx) (h.bound i)
  refine ⟨z,?_⟩
  have he : (A i).eval x = project v q b (value U.C (j.atPt x)) i := congrFun (ha x) i
  simp only [value,pullList,Fiber.centered,Quad.pull_eval,Quad.minus_eval,he,D,project,
    combine_eval,rowValue] at hz ⊢
  apply le_trans _ hz
  exact le_of_eq (congrArg abs (by ring))

end DK
end FourTerm
