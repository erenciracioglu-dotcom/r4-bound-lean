module

public import FourTermBound.DVXMidCount

@[expose] public section

/-!
# Counting the ranges of the list of middle maps

Written by Claude (step C7 for `SampleContacts`, part C7c). `midList_card`
bounds the size of the list of middle maps by the product of the sizes of
its four ranges. Three of them are counted here, as whole numbers:

* `good_frames_card`: the pivot frames of height `x` in dimension `M` are at
  most `(2⌈exp x⌉ + 1)^(M*M) * 2^M` (a table of whole numbers of absolute
  value at most `exp x`, and a set of rows);
* `freqSet_card`: zero and the listed partner frequencies of the keys are at
  most one plus the sum of the lengths of the lists;
* `labels_card`: the values of the frozen coordinates on a block are at most
  the product of the lengths of the block in the frozen directions.

The fourth range is the denominators up to a bound. No size in terms of the
scales of a chart is stated here.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

/-- A pivot frame as a table of whole numbers and a set of rows. -/
def frameCode {M : ℕ} (S : DK.Frame M) : (Fin M → Fin M → ℤ) × Finset (Fin M) :=
  (fun i j => S.M i j,S.free)

theorem frameCode_injective (M : ℕ) : Function.Injective (frameCode (M := M)) := by
  rintro ⟨M₁,d₁,f₁⟩ ⟨M₂,d₂,f₂⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have h1' : M₁ = M₂ := h1
  subst h1'
  subst h2
  rfl

/-- The number of pivot frames of height `x` in dimension `M`. -/
theorem good_frames_card (M : ℕ) (x : ℝ) :
    (good_frames_finite M x).toFinset.card ≤ (2 * ⌈exp x⌉₊ + 1) ^ (M * M) * 2 ^ M := by
  have hsub : (good_frames_finite M x).toFinset.image frameCode ⊆
      (Fintype.piFinset fun _ : Fin M => Fintype.piFinset fun _ : Fin M =>
        Finset.Icc (-(⌈exp x⌉₊ : ℤ)) (⌈exp x⌉₊ : ℤ)) ×ˢ
        (Finset.univ : Finset (Finset (Fin M))) := by
    intro c hc
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hc
    have hS' : S.good x := (Set.Finite.mem_toFinset _).mp hS
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_,Finset.mem_univ _⟩
    have h1 := abs_le.mp ((hS' i j).trans (Nat.le_ceil (exp x)))
    constructor
    · exact_mod_cast h1.1
    · exact_mod_cast h1.2
  have hI : (Finset.Icc (-(⌈exp x⌉₊ : ℤ)) (⌈exp x⌉₊ : ℤ)).card = 2 * ⌈exp x⌉₊ + 1 := by
    rw [Int.card_Icc]
    omega
  rw [← Finset.card_image_of_injective _ (frameCode_injective M)]
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  simp only [Finset.card_product,Fintype.card_piFinset,Finset.prod_const,hI,
    Finset.card_univ,Fintype.card_fin,Fintype.card_finset]
  rw [← pow_mul]

/-- The number of partner frequencies: zero and the lists of the keys. -/
theorem freqSet_card {n : ℕ} {κ : Type} (keys : Finset κ) {NN : κ → ℕ}
    (ξ : ∀ j, Fin (NN j) → Fin n → ℝ) :
    (freqSet keys ξ).card ≤ 1 + ∑ key ∈ keys, NN key := by
  unfold freqSet
  have h2 : (keys.biUnion fun key => Finset.univ.image (ξ key)).card ≤
      ∑ key ∈ keys, NN key :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun key _ =>
      Finset.card_image_le.trans (le_of_eq (by rw [Finset.card_univ,Fintype.card_fin])))
  have h1 := Finset.card_insert_le (0 : Fin n → ℝ)
    (keys.biUnion fun key => Finset.univ.image (ξ key))
  omega

/-- The number of values of the frozen coordinates on a block. -/
theorem labels_card {N m' : ℕ} (V : Progressions N) (τ : Fin m' → Fin N) :
    (V.support.image fun y (t : Fin m') => y (τ t)).card ≤ ∏ t, V.len (τ t) := by
  have hsub : (V.support.image fun y (t : Fin m') => y (τ t)) ⊆
      Fintype.piFinset fun t : Fin m' =>
        (Finset.Ico (0:ℤ) (V.len (τ t):ℤ)).image (fun j => V.base (τ t) + V.step * j) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [Progressions.support,Fintype.mem_piFinset] at hy
    exact Fintype.mem_piFinset.mpr fun t => hy (τ t)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine Finset.prod_le_prod fun t _ => ?_
  exact Finset.card_image_le.trans (le_of_eq (by simp))

end DX
end FourTerm
