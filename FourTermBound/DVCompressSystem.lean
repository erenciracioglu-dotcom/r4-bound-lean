module

public import FourTermBound.DVEquationsCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Catalogue
open Stacked

def unpack (C : Code d f) : System d f := univ.image C

lemma unpack_eq (C : Code d f) (x : Twin d f) :
    vanishes (unpack C) x ↔ ∀ i, rowValue (C i).1 x.1 + rowValue (C i).2 x.2 = 0 := by
  simp only [vanishes,unpack,forall_mem_image,mem_univ,forall_true_left]

lemma eval_flat (p : Eqn d f) (x : Twin d f) :
    rowValue (flatten p) (Fin.append x.1 x.2) = rowValue p.1 x.1 + rowValue p.2 x.2 := by
  rw [eval_pair]
  simp only [Fin.append_left,Fin.append_right]

structure Represents (R : System d f) (C : Code d f) (L : ℝ) : Prop where
  listed : C ∈ single d f L
  size : lowRows (unpack C) L
  same : ∀ x, vanishes (unpack C) x ↔ vanishes R x

lemma selected_code (R : System d f) : ∃ C : Code d f,
    (∀ i, C i ∈ R ∨ C i = 0) ∧ (∀ x, vanishes (unpack C) x ↔ vanishes R x) := by
  obtain ⟨M,hM⟩ := Signal.Selection.select (R.image flatten)
  have he (i : Fin (d+f)) : ∃ p : Eqn d f,
      (p ∈ R ∨ p = 0) ∧ (i ∉ M.free → flatten p = M.M i) := by
    by_cases hi : i ∈ M.free
    · exact ⟨0,Or.inr rfl,fun hn => (hn hi).elim⟩
    obtain ⟨p,hp,hh⟩ := mem_image.mp (hM.uses.2 i hi)
    exact ⟨p,Or.inl hp,fun _ => hh⟩
  choose C hC ha using he
  refine ⟨C,hC,fun x => ?_⟩
  rw [unpack_eq]
  constructor
  · intro hx r hr
    have hh : Fin.append x.1 x.2 ∈ Signal.nullspace (R.image flatten) := by
      apply (hM.iff _).mpr
      intro i hi
      rw [← ha i hi,eval_flat]
      exact hx i
    rw [← eval_flat r x]
    exact hh (flatten r) (mem_image_of_mem flatten hr)
  intro hx i
  obtain hm|hm := hC i
  · exact hx (C i) hm
  simp [hm,rowValue]

theorem represent (h : lowRows R L) : ∃ C : Code d f, Represents R C L := by
  obtain ⟨C,hc,he⟩ := selected_code R
  have hb (i) : smallRow (C i).1 (exp L) ∧ smallRow (C i).2 (exp L) := by
    obtain hm|hm := hc i
    · exact h _ hm
    rw [hm]
    constructor <;> intro j <;> simp <;> positivity
  refine ⟨C,tuples_mem.mpr (fun i => mem_product.mpr
    ⟨vectors_mem (hb i).1,vectors_mem (hb i).2⟩),?_,he⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact hb i

end Catalogue

end DH
end FourTerm
