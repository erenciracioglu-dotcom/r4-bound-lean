module

public import FourTermBound.DVObserve

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing

variable {n a l : ℕ}
namespace Progressions
variable (V : Progressions n)

def axis (i : Fin n) :=
  (Ico (0:ℤ) (V.len i:ℤ)).image (fun j => V.base i + V.step * j)

lemma mem_support (v : Pt n) : v ∈ V.support ↔ ∀ i, v i ∈ V.axis i :=
  Fintype.mem_piFinset

lemma axis_count (i : Fin n) : (V.axis i).card = V.len i := by
  have hs : (V.step:ℤ) ≠ 0 := by exact_mod_cast V.positive.ne'
  unfold axis
  rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h))]
  simp

end Progressions

namespace Blocks
variable (R : Blocks n a l) (V : Progressions n)

def choices : Finset (Pt a) := Fintype.piFinset (fun i => V.axis (R.r i))

def replace (p : Pt n × Pt a) : Pt n := fun j =>
  if (R.index.symm j).2 = 0 then p.2 (R.index.symm j).1 else p.1 j

lemma put_r (p : Pt n × Pt a) (i : Fin a) : R.replace p (R.r i) = p.2 i := by
  simp [replace,r]

lemma keep_x (p : Pt n × Pt a) (i : Fin a) (j : Fin l) : R.replace p (R.x i j) = p.1 (R.x i j) := by
  have h : (⟨2*j.val+1,by omega⟩: Fin (2*l+1)) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    simp at he
  simp [replace,x,h]

lemma keep_y (p : Pt n × Pt a) (i : Fin a) (j : Fin l) : R.replace p (R.y i j) = p.1 (R.y i j) := by
  have h : (⟨2*j.val+2,by omega⟩: Fin (2*l+1)) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    simp at he
  simp [replace,y,h]

lemma stays {p : Pt n × Pt a} (hp : p.1 ∈ V.support) (ht : p.2 ∈ R.choices V) :
    R.replace p ∈ V.support := by
  rw [Progressions.mem_support]
  intro j
  obtain ⟨⟨i,b⟩,rfl⟩ := R.index.surjective j
  by_cases hb : b = 0
  · subst b
    rw [show R.index (i,0) = R.r i from rfl,put_r]
    exact Fintype.mem_piFinset.mp ht i
  · simpa [replace,hb] using (V.mem_support p.1).mp hp (R.index (i,b))

lemma unique {p q : Pt n × Pt a} (hp : R.products p.1 = R.products q.1)
    (h : R.replace p = R.replace q) : p = q := by
  have hx (i : Fin a) (j : Fin l) : p.1 (R.x i j) = q.1 (R.x i j) := by
    rw [← R.keep_x p,← R.keep_x q,h]
  have hy (i : Fin a) (j : Fin l) : p.1 (R.y i j) = q.1 (R.y i j) := by
    rw [← R.keep_y p,← R.keep_y q,h]
  apply Prod.ext
  · funext j
    obtain ⟨⟨i,b⟩,rfl⟩ := R.index.surjective j
    by_cases hb : b = 0
    · subst b
      have he := congrFun hp i
      simp only [products,hx,hy] at he
      exact add_left_cancel (add_right_cancel he)
    · simpa [replace,hb] using congrFun h (R.index (i,b))
  · funext i
    rw [← R.put_r p,← R.put_r q,h]

/-- Once the paired variables and the output have been prescribed, at most one
linear input per block is possible. Include the empty product. -/
theorem slice_count (z : Pt a) :
    (V.support.filter fun x => R.products x = z).card * ∏ i, V.len (R.r i) ≤ V.support.card := by
  let s := V.support.filter fun x => R.products x = z
  have he : (R.choices V).card = ∏ i, V.len (R.r i) := by
    simp only [choices,Fintype.card_piFinset,Progressions.axis_count]
  rw [← he,← card_product]
  apply card_le_card_of_injOn R.replace
  · intro p hp
    obtain ⟨hp,ht⟩ := mem_product.mp hp
    exact R.stays V (mem_filter.mp hp).1 ht
  · intro p hp q hq h
    have hp' := (mem_filter.mp (mem_product.mp hp).1).2
    have hq' := (mem_filter.mp (mem_product.mp hq).1).2
    exact R.unique (hp'.trans hq'.symm) h

end Blocks
end FourTerm
