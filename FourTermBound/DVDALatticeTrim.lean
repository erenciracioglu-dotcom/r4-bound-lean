module

public import FourTermBound.DVDALatticeSides

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

open DG.Progression

lemma drop_empty (k : ℕ) (ω : Fin k → ℝ) :
    ∃ (m : ℕ) (e : Fin m → Fin k), Function.Injective e ∧
      (∀ i, 0 < side k (ω (e i))) ∧
      (∏ i, length (side k (ω i)) 1) =
      (∏ i, length (side k (ω (e i))) 1) := by
  let T := univ.filter fun i => 0 < side k (ω i)
  let e : Fin T.card → Fin k := fun i => (T.equivFin.symm i).val
  have hi : Function.Injective e := fun i j he =>
    T.equivFin.symm.injective (Subtype.ext he)
  have hm (i) : e i ∈ T := (T.equivFin.symm i).property
  refine ⟨_,e,hi,fun i => (mem_filter.mp (hm i)).2,?_⟩
  have he : (∏ i ∈ T, length (side k (ω i)) 1) =
      ∏ i, length (side k (ω i)) 1 := by
    apply prod_subset (subset_univ T)
    intro i _ hn
    have hz : side k (ω i) = 0 := Nat.eq_zero_of_not_pos
      (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [length_one,hz,Nat.cast_zero,mul_zero,zero_add]
  rw [← he]
  symm
  refine prod_bij (fun i _ => e i) (fun i _ => hm i)
    (fun _ _ _ _ h => hi h) ?_ (fun _ _ => rfl)
  intro i h
  exact ⟨T.equivFin ⟨i,h⟩,mem_univ _,by simp [e]⟩

lemma trim (h : Free F Y ω) (hr : 0 ≤ r) (hh : r*(∏ i, ω i) ≤ 4^k) :
    ∃ (m : ℕ) (Z : Fin m → Pt n) (l : Fin m → ℝ) (M : Fin m → ℕ),
      Free F Z l ∧ (∀ i, 0 < M i) ∧
      (∀ v ∈ box M 16, ∑ i, |(v i:ℝ)| * l i ≤ 1/8) ∧
      r ≤ (4*scale k)^k*(box M 1).card := by
  obtain ⟨m,e,hi,hp,he⟩ := drop_empty k ω
  have hm : m ≤ k := by simpa using Fintype.card_le_of_injective e hi
  have hz : Free F (Y ∘ e) (ω ∘ e) :=
    ⟨h.independent.comp e hi,fun i => h.pos _,fun i => h.small _⟩
  refine ⟨m,Y ∘ e,ω ∘ e,fun i => side k (ω (e i)),hz,hp,fun _ hv => side_sum hm hz hv,?_⟩
  rw [count _ zero_le_one,← he]
  exact side_product h hr hh

end DA.Lattice
end FourTerm
