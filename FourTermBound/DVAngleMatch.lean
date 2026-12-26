module

public import FourTermBound.DVInserted

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {m : ℕ} {D : DJ.Expansion F (b^2)}

variable {θ φ : β → Vec m} {H : AddSubgroup (Vec k)}
    (T : Inserted F H s r m)
    {ok : (β → Pair d k) → Prop}

/-- For fixed sample data, every common kernel shift admits a factor
description with the required geometric bounds. -/
def Inserted.outputs (a : β → ℝ) (θ φ : β → Vec m)
    (ok : (β → Pair d k) → Prop) :=
  ∀ x ∈ T.core a θ, ∃ g, ok g ∧
    ∀ i ∈ s, equivalent F H (T.formula i (φ i+x)) (g i)

lemma Inserted.adjust (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (ht : η+r/100 ≤ avg s fun i => a i * (projected F H).read (T.formula i (θ i)))
    (hm : T.matched a θ φ) (ho : T.outputs a θ φ ok) :
    ∃ g, ok g ∧ η < avg s fun i => a i * (projected F H).read (g i) := by
  have hu : η+r/100 ≤ avg s fun i => a i * (T.test i).F 0 (θ i) := by
    refine ht.trans_eq (avg.congr fun i hi => ?_)
    rw [T.apply hi]
  obtain ⟨x,hx,hv⟩ := angle T.large hs ha (fun _ hi => T.data hi) T.room hu
    (fun i => φ i - θ i) (T.subtract hm)
  obtain ⟨g,hg,he⟩ := ho x hx
  refine ⟨g,hg,hv.trans_eq (avg.congr ?_)⟩
  intro i hi
  rw [T.apply hi,show θ i+(x+(φ i-θ i)) = φ i+x by abel,projected_same _ _ (he i hi)]

lemma Inserted.conclude (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (ht : η+r/100 ≤ avg s fun i => a i * (projected F H).read (T.formula i (θ i)))
    (hm : T.matched a θ φ) (ho : T.outputs a θ φ ok) :
    ∃ g, ok g ∧ ∃ v : Vec k, Bounded v 1 ∧
      η < avg s fun i => a i * F.F (g i).1 ((g i).2+v) := by
  obtain ⟨g,hg,h⟩ := T.adjust hs ha ht hm ho
  exact ⟨g,hg,pick F H (fun i => (g i).1) (fun i => (g i).2) hs ha h⟩

end Signal
end FourTerm
