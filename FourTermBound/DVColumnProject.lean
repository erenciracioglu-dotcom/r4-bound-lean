module

public import FourTermBound.DVIndexBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace avg
variable {α ι κ : Type}
  {e : κ → ι}

def put (e : κ → ι) (x : ι → α) (y : κ → α) (i : ι) :=
  if h : ∃ t, e t = i then y h.choose else x i

lemma put_read (h : Function.Injective e) (x : ι → α) (y : κ → α) :
    put e x y ∘ e = y := by
  funext t
  unfold Function.comp put
  split
  next ht => exact congrArg y (h ht.choose_spec)
  next ht => exact False.elim (ht ⟨t,rfl⟩)

def swapPart (e : κ → ι) (p : (ι → α) × (κ → α)) := (put e p.1 p.2,p.1 ∘ e)

lemma swapPart_twice (h : Function.Injective e) : Function.Involutive (swapPart (α:=α) e) := by
  rintro ⟨x,y⟩
  simp only [swapPart,put_read h,Prod.mk.injEq,and_true]
  funext i
  by_cases ht : ∃ t, e t = i
  · simp [put,ht,ht.choose_spec]
  simp [put,ht]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem projection (S : ι → Finset α) (hs : (Fintype.piFinset S).Nonempty)
    (he : Function.Injective e) (f : (κ → α) → ℝ) :
    avg (Fintype.piFinset S) (fun x => f (x ∘ e)) = avg (Fintype.piFinset (S ∘ e)) f := by
  have ht : (Fintype.piFinset (S ∘ e)).Nonempty := Fintype.piFinset_nonempty.mpr (fun k => Fintype.piFinset_nonempty.mp hs (e k))
  have hm : ∀ u ∈ (Fintype.piFinset S) ×ˢ (Fintype.piFinset (S ∘ e)),
      swapPart e u ∈ (Fintype.piFinset S) ×ˢ (Fintype.piFinset (S ∘ e)) := by
    rintro ⟨x,y⟩ hu
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    replace hx := Fintype.mem_piFinset.mp hx
    replace hy := Fintype.mem_piFinset.mp hy
    apply mem_product.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_,Fintype.mem_piFinset.mpr fun k => hx (e k)⟩
    intro i
    change put e x y i ∈ S i
    unfold put
    split
    next hi => simpa only [Function.comp_apply,hi.choose_spec] using hy hi.choose
    exact hx i
  rw [← redraw ht (swapPart e) hm (swapPart_twice he)]
  simp only [swapPart,put_read he,avg.const hs]

end avg
end FourTerm
