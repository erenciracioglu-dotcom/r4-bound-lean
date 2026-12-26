module

public import FourTermBound.DVDEFull
public import FourTermBound.DVRows
public import FourTermBound.DVCongruence

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

def cell (I : Box) (D : ℕ) (o : Pt I.n) : Set (Pt I.n) :=
  {x | x ∈ I.sites ∧ Matches D x o}

/-- The equal-length part of a residue class at modulus Dq. -/
structure Child (I : Box) (D : ℕ) (o : Pt I.n) (q : ℕ) (V : Progressions I.n) : Prop where
  step : V.step = D*q
  base : ∀ i, 0 ≤ V.base i ∧ V.base i < V.step
  belongs : Matches D V.base o
  lengths : ∀ i, V.len i = I.H i/V.step

lemma cell_subset (h : Matches D p o) : cell I (D*q) p ⊆ cell I D o :=
  fun _ hx => ⟨hx.1,((hx.2).mod (dvd_mul_right _ _)).trans h⟩

lemma Child.pair (h : Child I D o q V) (h' : Child I D o q W) : Siblings V W D := by
  have hs := h.step.trans h'.step.symm
  have hp : 0 < D*q := h.step ▸ V.positive
  refine ⟨Nat.pos_of_mul_pos_right hp,h.step.symm ▸ dvd_mul_right D q,hs,
    funext fun i => by rw [h.lengths,h'.lengths,hs],h.belongs.trans h'.belongs.symm,?_⟩
  intro i
  have h₁ := h.base i
  have h₂ := h'.base i
  rw [← hs] at h₂
  have hh : |V.base i-W.base i| ≤ (V.step:ℤ) := by rw [abs_le]; omega
  exact_mod_cast hh

lemma Child.lower (h : Child I D o q V) : LongPart I V := by
  intro i
  have h₁ : I.H i < V.step*(V.len i+1) := by
    have ht := Nat.mod_lt (I.H i) V.positive
    have he := Nat.mod_add_div (I.H i) V.step
    rw [h.lengths,mul_add,mul_one]
    omega
  have h₂ := Nat.mul_le_mul_left V.step
    (show V.len i+1 ≤ 2*V.len i by have := V.nonempty i; omega)
  have he : I.H i ≤ 2*V.step*V.len i := by
    apply (h₁.le.trans h₂).trans
    exact le_of_eq (by ring)
  exact_mod_cast he

lemma Child.inside (h : Child I D o q V) (x : Pt I.n) (hx : x ∈ V.support) :
    x ∈ cell I V.step V.base := by
  rw [← V.image_point] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  constructor
  · rw [I.mem]
    intro i
    have ht := (V.box.mem _).mp hz i
    change 0 ≤ z i ∧ z i < (V.len i:ℤ) at ht
    have hg : (V.step:ℤ)*V.len i ≤ I.H i := by
      rw [h.lengths]
      exact_mod_cast Nat.mul_div_le (I.H i) V.step
    have hh := mul_le_mul_of_nonneg_left (show z i+1 ≤ (V.len i:ℤ) by omega)
      (Int.natCast_nonneg V.step)
    rw [mul_add,mul_one] at hh
    have hb := h.base i
    exact ⟨add_nonneg hb.1 (mul_nonneg (Int.natCast_nonneg _) ht.1),
      show V.base i + (V.step:ℤ)*z i < I.H i by omega⟩
  intro i
  rw [Progressions.point,add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma Child.sub (h : Child I D o q V) (x : Pt I.n) (hx : x ∈ V.support) :
    x ∈ cell I D o := by
  have hh := h.inside x hx
  rw [h.step] at hh
  exact cell_subset h.belongs hh

end Branch

end DE
end FourTerm
