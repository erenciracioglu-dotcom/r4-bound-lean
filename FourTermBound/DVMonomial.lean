module

public import FourTermBound.DVDOAffine
public import FourTermBound.DVDesignated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM FiberSum FiberSum.Split
variable {n j k : ℕ} {X : Table n j} {e : Moving j × Bool → Fin n}


def num : Var n → ℕ
  | none => 0
  | some i => i.val+1

/-- Ordinary monomials. The absent variable represents the scalar 1. -/
abbrev Mono (n : ℕ) := {p : Tensor n // num p.1 ≤ num p.2}

def mon (s t : Var n) : Mono n := 
  if h : num s ≤ num t then ⟨(s,t),h⟩ else ⟨(t,s),le_of_not_ge h⟩

lemma mon_cases (s t : Var n) :
    (mon s t).val = (s,t) ∨ (mon s t).val = (t,s) := by
  unfold mon
  split
  · exact Or.inl rfl
  exact Or.inr rfl

lemma mon_eq {s t u v : Var n} (h : mon s t = mon u v) :
    (s=u ∧ t=v) ∨ (s=v ∧ t=u) := by
  have hx := congrArg Subtype.val h
  rcases mon_cases s t with hs|hs <;> rcases mon_cases u v with hu|hu <;>
    rw [hs,hu,Prod.mk.injEq] at hx
  · exact .inl hx
  · exact .inr hx
  · exact .inr hx.symm
  exact .inl hx.symm

lemma mon_count : Fintype.card (Mono n) ≤ (n+1)^2 := by
  apply (Fintype.card_subtype_le _).trans
  simp [Tensor,Var,sq]

def tag (e : Moving j × Bool → Fin n) : Pos j → Mono n
  | .inl none => mon none none
  | .inl (some i) => mon (some (e (.inl i,false))) (some (e (.inl i,true)))
  | .inr p => mon (some (e (.inr p,false))) (some (e (.inr p,true)))

lemma tag_root : tag e (root j) = mon none none := rfl

lemma tag_location (t : Moving j) :
    tag e (location t) = mon (some (e (t,false))) (some (e (t,true))) := by
  cases t <;> rfl

lemma tag_injective (he : Function.Injective e) : Function.Injective (tag e) := by
  intro c d h
  rcases pos_cases c with rfl|⟨s,rfl⟩ <;> rcases pos_cases d with rfl|⟨t,rfl⟩
  · rfl
  · rw [tag_root,tag_location] at h
    rcases mon_eq h with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
  · rw [tag_root,tag_location] at h
    rcases mon_eq h with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
  rw [tag_location,tag_location] at h
  rcases mon_eq h with ⟨h,_⟩|⟨h,_⟩ <;>
    exact congrArg location (congrArg Prod.fst (he (Option.some.inj h)))

def slot (he : Function.Injective e) : Pos j ↪ Mono n := ⟨tag e,tag_injective he⟩

end Cubes.Count
end FourTerm
