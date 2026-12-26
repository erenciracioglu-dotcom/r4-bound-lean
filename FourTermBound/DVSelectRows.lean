module

public import FourTermBound.DVFrame
public import FourTermBound.DVReassemble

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

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

open DK Matrix
namespace Selection
variable {R : Finset (Pt m)} {S : Frame m}

/-- The free rows retain their standard unit vectors. -/
def Uses (R : Finset (Pt m)) (S : Frame m) :=
  (∀ i, i ∈ S.free → S.M i = (1 : Rows m) i) ∧
  (∀ i, i ∉ S.free → S.M i ∈ R)

structure Basis (R : Finset (Pt m)) (S : Frame m) : Prop where
  uses : Uses R S
  covers : ∀ y : Vec m, S.space.mem y → y ∈ nullspace R

theorem select (R : Finset (Pt m)) : ∃ S, Basis R S := by
  let P (j : ℕ) := ∃ S, Uses R S ∧ S.free.card = j
  have hp : ∃ j, P j :=
    ⟨_,Frame.start m,⟨fun _ _ => rfl,fun i hi => (hi (mem_univ i)).elim⟩,rfl⟩
  obtain ⟨S,hs,he⟩ := Nat.find_spec hp
  refine ⟨S,hs,?_⟩
  intro y hy u hu
  by_contra hn
  obtain ⟨i,hi,hp'⟩ := S.pivot u ⟨y,hy,hn⟩
  let T : Frame m := ⟨S.M.updateRow i u,hp',S.free.erase i⟩
  have ht : Uses R T := by
    constructor
    · intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      simpa only [T,updateRow_ne hne] using hs.1 j hj'
    intro j hj
    by_cases h : j = i
    · subst j
      simpa only [T,updateRow_self] using hu
    have h₀ : j ∉ S.free := fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩)
    simpa only [T,updateRow_ne h] using hs.2 j h₀
  have h₀ := Nat.find_min' hp (show P T.free.card from ⟨T,ht,rfl⟩)
  have h₁ : T.free.card+1 = S.free.card := card_erase_add_one hi
  omega

lemma Uses.height (h : Uses R S) (hB : 0 ≤ B) (hb : ∀ u ∈ R, smallRow u (exp B)) :
    S.good B := by
  intro i
  by_cases hi : i ∈ S.free
  · rw [h.1 i hi]
    exact Frame.start_good hB i
  exact hb _ (h.2 i hi)

lemma Basis.iff (h : Basis R S) (y : Vec m) :
    y ∈ nullspace R ↔ ∀ i, i ∉ S.free → rowValue (S.M i) y = 0 :=
  ⟨fun hy i hi => hy _ (h.uses.2 i hi),fun hy => h.covers y ((S.mem y).mpr hy)⟩

lemma Basis.equal (h : Basis R S) {u v : Vec m}
    (he : ∀ i, i ∉ S.free → rowValue (S.M i) u = rowValue (S.M i) v) :
    ∀ t ∈ R, rowValue t u = rowValue t v := by
  have h' : u-v ∈ nullspace R := by
    apply (h.iff _).mpr
    intro i hi
    rw [sub_eq_add_neg,char_add,he i hi,← char_add,add_neg_cancel]
    simp [rowValue]
  intro t ht
  have hf := char_add t (u-v) v
  rw [sub_add_cancel,h' t ht,zero_add] at hf
  exact hf

end Selection

end Signal
end FourTerm
