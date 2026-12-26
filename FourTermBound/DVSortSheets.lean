module

public import FourTermBound.DVClassified

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


lemma partition [Fintype χ] (P : χ → Prop) :
    ∃ a l, ∃ e : Fin a ⊕ Fin l ≃ χ, (∀ i, P (e (.inl i))) ∧ ∀ j, ¬ P (e (.inr j)) := by
  let e := (Fintype.equivFin { i // P i }).symm
  let f := (Fintype.equivFin { i // ¬ P i }).symm
  exact ⟨_,_,(Equiv.sumCongr e f).trans (Equiv.sumCompl P),
    fun i => (e i).property,fun j => (f j).property⟩

lemma sort [Fintype χ] (σ : χ → ℝ) (p : ℕ) :
    ∃ k o a l, ∃ e : Classes k o a l ≃ χ,
      (∀ i, (T p:ℝ)^1000 < σ (e (.inl i))) ∧
      (∀ i, σ (e (.inr (.inl i))) < exp (10*B p)) ∧
      (∀ i, exp (10*B p) ≤ σ (e (.inr (.inr i))) ∧
        σ (e (.inr (.inr i))) ≤ (T p:ℝ)^1000) ∧
      (∀ i, exp (B p^100000) < σ (e (.inr (.inr (.inl i))))) ∧
      (∀ i, σ (e (.inr (.inr (.inr i)))) ≤ exp (B p^100000)) := by
  obtain ⟨k,n,e,hk,hn⟩ := partition (fun i => (T p:ℝ)^1000 < σ i)
  obtain ⟨o,m,f,ho,hm⟩ := partition (fun i => σ (e (.inr i)) < exp (10*B p))
  obtain ⟨a,l,g,ha,hl⟩ := partition (fun i =>
    exp (B p^100000) < σ (e (.inr (f (.inr i)))))
  let u := (Equiv.sumCongr (Equiv.refl (Fin o)) g).trans f
  refine ⟨k,o,a,l,(Equiv.sumCongr (Equiv.refl (Fin k)) u).trans e,hk,ho,?_,ha,
    fun i => le_of_not_gt (hl i)⟩
  exact fun i => ⟨le_of_not_gt (hm (g i)),le_of_not_gt (hn (f (.inr (g i))))⟩

end DL
end FourTerm
