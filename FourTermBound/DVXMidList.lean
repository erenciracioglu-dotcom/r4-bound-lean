module

public import FourTermBound.DVXMidFactor
public import FourTermBound.DVRowCost
public import FourTermBound.DVPhaseSeveral

@[expose] public section

/-!
# The list of middle maps

Written by Claude (step C7 for `SampleContacts`, part C7c: the list `Y`).
The middle map `midMap` of a window depends on the fixed pattern `gs` and
the map `K₀`, which are the same for all samples, on the corner `c₀` of the
block, and on four things that change with the sample or the point: the
denominator `q`, the pivot frame `S`, the partner frequencies `ξ` and the
labels. Here each of the four gets a finite range, and `midList` is the
image of `midMap` over the product of the ranges:

* `q` at most a bound `Qm`;
* `S` a frame of height at most `exp xB` (`good_frames_finite`: there are
  finitely many);
* every `ξ j` in a finite set `Xi` (`freqSet`: zero and the listed
  frequencies of the keys);
* the labels in a finite set `labs`.

`midMap_mem_list` is the membership. `denominator_bound_two` is
`denominator_bound` with separate scales for the frame and for the parts.
The size of the list is not bounded here.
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

variable {n m' d k : ℕ}

/-- The denominator of the right factor of a window, with one scale for the
pivot frame and one for the parts of the row equations. -/
theorem denominator_bound_two {M : ℕ} {J : Box} {Ls : ℝ} {g : Fin M → Pt J.n → ℝ}
    (R : ∀ j, Phase.Parts J Ls (g j)) {S : DK.Frame M} {step q : ℕ} {b Lq Bs : ℝ}
    (hm : (M:ℝ) ≤ Bs) (hg : S.good Bs) (hs : (step:ℝ) ≤ exp b) (hq : (q:ℝ) ≤ exp Lq) :
    ((step ^ 2 * (2 * (Signal.Selection.denominator S * Phase.commonQ R * q)) : ℕ) : ℝ) ≤
      exp (2*b + 1 + (4*M*Bs + M*Ls) + Lq) := by
  have h1 : ((step:ℝ))^2 ≤ exp (2*b) := by
    have e : exp (2*b) = (exp b)^2 := by
      rw [show (2:ℝ)*b = b + b by ring,exp_add]
      ring
    rw [e]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h3 : (Signal.Selection.denominator S : ℝ) * (Phase.commonQ R : ℝ) ≤
      exp (4*M*Bs + M*Ls) := by
    rw [exp_add]
    exact mul_le_mul (Signal.Selection.denominator_le hm hg) (Phase.common_le R)
      (Nat.cast_nonneg _) (exp_pos _).le
  have e : exp (2*b + 1 + (4*M*Bs + M*Ls) + Lq) =
      exp (2*b) * (exp 1 * (exp (4*M*Bs + M*Ls) * exp Lq)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [e]
  push_cast
  apply mul_le_mul h1 _ (by positivity) (exp_pos _).le
  apply mul_le_mul h2 _ (by positivity) (exp_pos _).le
  exact mul_le_mul h3 hq (Nat.cast_nonneg _) (exp_pos _).le

/-- There are finitely many pivot frames of a given height. -/
theorem good_frames_finite (M : ℕ) (x : ℝ) : {S : DK.Frame M | S.good x}.Finite := by
  let φ : DK.Frame M → (Fin M → Fin M → ℤ) × Finset (Fin M) :=
    fun S => (fun i j => S.M i j,S.free)
  have hφ : Function.Injective φ := by
    rintro ⟨M₁,d₁,f₁⟩ ⟨M₂,d₂,f₂⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have h1' : M₁ = M₂ := h1
    subst h1'
    subst h2
    rfl
  have hT : (Set.pi Set.univ (fun _ : Fin M => Set.pi Set.univ
      (fun _ : Fin M => Set.Icc (-(⌈exp x⌉₊ : ℤ)) (⌈exp x⌉₊ : ℤ))) ×ˢ
      (Set.univ : Set (Finset (Fin M)))).Finite :=
    Set.Finite.prod (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _)
      Set.finite_univ
  refine (Set.Finite.preimage (hφ.injOn) hT).subset fun S hS => ?_
  refine ⟨fun i _ j _ => ?_,Set.mem_univ _⟩
  have h1 := abs_le.mp ((hS i j).trans (Nat.le_ceil (exp x)))
  constructor
  · exact_mod_cast h1.1
  · exact_mod_cast h1.2

/-- The middle map of a window written without the insertion: the inserted
map is `DH.expand` after `evStack`. -/
def midMapRaw (F : Test d k) (gs : Orbit n d k) (K₀ : Vec d →ₗ[ℝ] Vec d) (q : ℕ)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ lab : Pt m') : Pt n → Signal.Pair d k :=
  fun i => F.G.prod (DH.pointAt gs i)
    (((DH.expand k q K₀).comp (evStack (lab - c₀)))
      (Signal.Selection.inverse S (-siteVec ξ i)))

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d}

lemma midMap_raw (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k) (q : ℕ)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ lab : Pt m') :
    midMap hi gs q S ξ c₀ lab = midMapRaw F gs K₀ q S ξ c₀ lab := rfl

/-- Zero and the listed frequencies of the keys. -/
def freqSet {κ : Type} (keys : Finset κ) {NN : κ → ℕ} (ξ : ∀ j, Fin (NN j) → Fin n → ℝ) :
    Finset (Fin n → ℝ) :=
  insert 0 (keys.biUnion fun key => Finset.univ.image (ξ key))

lemma zero_mem_freqSet {κ : Type} (keys : Finset κ) {NN : κ → ℕ}
    (ξ : ∀ j, Fin (NN j) → Fin n → ℝ) : (0 : Fin n → ℝ) ∈ freqSet keys ξ :=
  Finset.mem_insert_self _ _

lemma mem_freqSet {κ : Type} {keys : Finset κ} {NN : κ → ℕ}
    (ξ : ∀ j, Fin (NN j) → Fin n → ℝ) {key : κ} (hk : key ∈ keys) (i : Fin (NN key)) :
    ξ key i ∈ freqSet keys ξ :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨key,hk,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- The list of middle maps: the image of `midMapRaw` over the denominators
up to `Qm`, the frames of height `exp xB`, the partner frequencies in `Xi`
and the labels in `labs`. -/
def midList (F : Test d k) (gs : Orbit n d k) (K₀ : Vec d →ₗ[ℝ] Vec d) (Qm : ℕ) (xB : ℝ)
    (Xi : Finset (Fin n → ℝ)) (c₀ : Pt m') (labs : Finset (Pt m')) :
    Finset (Pt n → Signal.Pair d k) :=
  ((Finset.range (Qm + 1)) ×ˢ ((good_frames_finite (d + k * (m' + 1)) xB).toFinset ×ˢ
      ((Fintype.piFinset fun _ : Fin (d + k * (m' + 1)) => Xi) ×ˢ labs))).image
    (fun x => midMapRaw F gs K₀ x.1 x.2.1 x.2.2.1 c₀ x.2.2.2)

/-- A middle map with data in the four ranges is in the list. -/
theorem midMap_mem_list (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    {q Qm : ℕ} {xB : ℝ} {S : DK.Frame (d + k * (m' + 1))}
    {ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ} {Xi : Finset (Fin n → ℝ)} (c₀ : Pt m')
    {lab : Pt m'} {labs : Finset (Pt m')} (hq : q ≤ Qm) (hS : S.good xB)
    (hξ : ∀ j, ξ j ∈ Xi) (hlab : lab ∈ labs) :
    midMap hi gs q S ξ c₀ lab ∈ midList F gs K₀ Qm xB Xi c₀ labs := by
  rw [midMap_raw]
  exact Finset.mem_image.mpr ⟨(q,S,ξ,lab),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq),
      Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hS,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hξ,hlab⟩⟩⟩,rfl⟩

end DX
end FourTerm
