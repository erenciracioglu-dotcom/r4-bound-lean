module

public import FourTermBound.DVParity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


theorem largest_fiber {α β : Type} [DecidableEq β] {S : Finset α}
    (hs : S.Nonempty) (f : α → β) :
    ∃ a ∈ S, S.card ≤ (S.image f).card * (S.filter fun x => f x = f a).card := by
  obtain ⟨b,hb,h⟩ := (S.image f).exists_max_image
    (fun y => (S.filter fun x => f x = y).card) (hs.image f)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  refine ⟨a,ha,?_⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to (fun _ hx => mem_image_of_mem f hx) _ h

namespace Dyadic
variable {D : ℕ} {S : Finset (Pt D)}

def half (v : Pt D) : Pt D := fun i => v i / 2

lemma halve {x y : Pt D} (h : parity x = parity y) (i : Fin D) :
    x i - y i = 2*(half x i - half y i) := by
  have he := (ZMod.intCast_eq_intCast_iff (x i) (y i) 2).mp (congrFun h i)
  change x i % 2 = y i % 2 at he
  unfold half
  omega

def diffs (S : Finset (Pt D)) (a : Pt D) := S.image (fun x => x-a)

lemma count_via {B : Finset (Pt D)} {a : Pt D} (h : ∀ x ∈ diffs S a, Spans B x) :
    (S.image parity).card ≤ 2^B.card := by
  have sub : S.image parity ⊆ ((diffs S a).image parity).image (fun r => r+parity a) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨parity (x-a),mem_image_of_mem _ (mem_image_of_mem _ hx),?_⟩
    funext i
    simp [parity]
  exact (card_le_card sub).trans (card_image_le.trans (count_parities h))

def confined (S : Finset (Pt D)) (N : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i - y i| ≤ (N:ℤ)

lemma bound_exists (S : Finset (Pt D)) : ∃ N, confined S N := by
  let dist := fun v : Pt D × Pt D => ∑ i, (v.1 i - v.2 i).natAbs
  refine ⟨∑ v ∈ S ×ˢ S, dist v,?_⟩
  intro x hx y hy i
  have h₀ : (x i - y i).natAbs ≤ dist (x,y) :=
    single_le_sum (f:=fun j => (x j-y j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h₁ := h₀.trans (single_le_sum (f:=dist) (fun _ _ => Nat.zero_le _)
    (mem_product.mpr ⟨hx,hy⟩))
  rw [abs_le]
  omega

structure Shrink (S T : Finset (Pt D)) : Prop where
  count : S.card ≤ (S.image parity).card * T.card
  lift : ∀ x ∈ T, ∀ y ∈ T, ∃ u ∈ S, ∃ v ∈ S, ∀ i, u i-v i = 2*(x i-y i)

lemma shrink (h : S.Nonempty) : ∃ T, Shrink S T := by
  obtain ⟨a,ha,hc⟩ := largest_fiber h parity
  let V := S.filter fun x => parity x = parity a
  have eq {x y : Pt D} (hx : x ∈ V) (hy : y ∈ V) : parity x = parity y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hin : Set.InjOn half (V : Set (Pt D)) := by
    intro x hx y hy e
    funext i
    have hh := halve (eq hx hy) i
    rw [e] at hh
    omega
  refine ⟨V.image half, ⟨?_,?_⟩⟩
  · rwa [card_image_iff.mpr hin]
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,halve (eq hu hv)⟩

theorem Shrink.reduce {T : Finset (Pt D)} {N : ℕ} (h : Shrink S T) (hN : confined S (N+1)) :
    confined T N := by
  intro x hx y hy i
  obtain ⟨u,hu,v,hv,he⟩ := h.lift x hx y hy
  have hl := hN u hu v hv i
  rw [he,abs_le] at hl
  rw [abs_le]
  omega

end Dyadic
end FourTerm
