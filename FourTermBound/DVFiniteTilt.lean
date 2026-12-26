module

public import FourTermBound.DVEvents

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
variable {α β : Type} {Q : Rule α} {w : α → ℝ}

def live (Q : Rule α) (w : α → ℝ) (x : α) := x ∈ Q.nodes ∧ 0 < w x

/-- Only positive samples need to be decoded. The first component
of an output recovers its input, so distinct samples stay distinct. -/
structure Decode (Q : Rule α) (w : α → ℝ) (view : β → α) where
  get : {x // Q.live w x} → β
  back : ∀ x, view (get x) = x.val

namespace Decode
variable {view : β → α} (D : Decode Q w view)

def support : Finset β := (Q.nodes.subtype (Q.live w)).image D.get

lemma injective : Function.Injective D.get := by
  intro x y h
  exact Subtype.ext ((D.back x).symm.trans ((congrArg view h).trans (D.back y)))

lemma realized {y : β} (h : y ∈ D.support) : ∃ x, D.get x = y := by
  obtain ⟨x,_,he⟩ := mem_image.mp h
  exact ⟨x,he⟩

lemma corresponds {y : β} (h : y ∈ D.support) : Q.live w (view y) := by
  obtain ⟨x,rfl⟩ := D.realized h
  rw [D.back]
  exact x.property

def density (Q : Rule α) (w : α → ℝ) (view : β → α) (y : β) :=
  Q.weight (view y) * w (view y) / Q.apply w

lemma sum_exact (hw : ∀ x ∈ Q.nodes, 0 ≤ w x) (F : β → ℝ) (g : α → ℝ)
    (he : ∀ x : {x // Q.live w x}, g x.val = w x.val * F (D.get x))
    (hz : ∀ x ∈ Q.nodes, w x = 0 → g x = 0) :
    ∑ y ∈ D.support, density Q w view y * F y = Q.apply g / Q.apply w := by
  rw [support,sum_image D.injective.injOn]
  calc
    _ = ∑ x ∈ Q.nodes.subtype (Q.live w), Q.weight x.val * g x.val / Q.apply w := by
      apply sum_congr rfl
      intro x _
      rw [density,D.back,he x,div_mul_eq_mul_div,mul_assoc]
    _ = _ := by
      rw [sum_subtype_eq_sum_filter (f:=fun x => Q.weight x * g x / Q.apply w)]
      unfold apply
      simp only [div_eq_mul_inv,sum_mul]
      apply sum_subset (filter_subset _ _)
      intro x hx hh
      have hn : ¬ 0 < w x := fun e => hh (mem_filter.mpr ⟨hx,hx,e⟩)
      rw [hz x hx ((hw x hx).antisymm' (not_lt.mp hn)),mul_zero,zero_mul]

def tilted (hw : ∀ x ∈ Q.nodes, 0 ≤ w x) (hp : 0 < Q.apply w) : Rule β where
  nodes := D.support
  weight := density Q w view
  pos y hy := div_nonneg (mul_nonneg (Q.pos _ (D.corresponds hy).1)
    (D.corresponds hy).2.le) hp.le
  total := by
    have h := D.sum_exact hw (fun _ => 1) w (by simp) (fun _ _ h => h)
    simpa only [mul_one,div_self hp.ne'] using h.le

lemma weighted (hw : ∀ x ∈ Q.nodes, 0 ≤ w x) (hp : 0 < Q.apply w)
    (F : β → ℝ) (g : α → ℝ) (he : ∀ x : {x // Q.live w x}, g x.val = w x.val * F (D.get x))
    (hz : ∀ x ∈ Q.nodes, w x = 0 → g x = 0) :
    (D.tilted hw hp).apply F = Q.apply g / Q.apply w :=
  D.sum_exact hw F g he hz

lemma project (hw : ∀ x ∈ Q.nodes, 0 ≤ w x) (hp : 0 < Q.apply w) (f : α → ℝ) :
    (D.tilted hw hp).apply (fun y => f (view y)) =
      Q.apply (fun x => f x * w x) / Q.apply w := by
  apply D.weighted
  · intro x
    simp only [D.back,mul_comm]
  intro x _ h
  rw [h,mul_zero]

lemma full (hw : ∀ x ∈ Q.nodes, 0 ≤ w x) (hp : 0 < Q.apply w) :
    (D.tilted hw hp).apply (fun _ => 1) = 1 := by
  simpa only [one_mul,div_self hp.ne'] using D.project hw hp (fun _ => 1)

end Decode
end Rule
end FourTerm
