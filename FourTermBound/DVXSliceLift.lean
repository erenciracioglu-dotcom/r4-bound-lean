module

public import FourTermBound.DVXSliceProbe

@[expose] public section

/-!
# A part of one slice as a progression of the whole box

Written by Claude (step C6 for `SampleContacts`; DS section 4, "All parts
can be products of progressions of common step, with singleton z"). A
progression `o` of kept indices, placed in a window at one frozen value
`w`, is a progression of the whole space of variables with one point in
each frozen direction (`liftPart`). Its points are the points `slicePoint`
of the indices of `o`, means over it are means over `o`, and it is a slice
of the whole box as soon as the window and `o` are slices and the sides of
the box in the frozen directions are at most `exp b`. This is the form in
which the models for the actual sampling rule (`affine_partner_piece`) can
be applied to a part of one slice.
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
open DN DN.Groups DI.Sample

variable {n m m' d k N : ℕ}

/-- A progression of kept indices, placed in the window at frozen value `w`. -/
def liftPart (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (o : Progressions m)
    (w : Pt m') : Progressions N where
  step := V.step * o.step
  positive := Nat.mul_pos V.positive o.positive
  base := slicePoint V σ o.base w
  len i := Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm i)
  nonempty i := by
    show 0 < Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm i)
    generalize σ.symm i = t
    cases t using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact o.nonempty j
    | right j =>
      rw [Fin.append_right]
      exact Nat.one_pos

/-- The index of a point of the part, as an index of the lifted progression. -/
def liftIndex (σ : Fin (m + m') ≃ Fin N) (u : Pt m) : Pt N :=
  (Fin.append u (0 : Pt m')) ∘ σ.symm

lemma liftIndex_inj (σ : Fin (m + m') ≃ Fin N) :
    Function.Injective (liftIndex (m':=m') σ) := by
  intro x y h
  funext j
  have h1 := congrFun h (σ (Fin.castAdd m' j))
  simp only [liftIndex,Function.comp_apply,Equiv.symm_apply_apply,Fin.append_left] at h1
  exact h1

lemma liftPart_point (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (o : Progressions m)
    (w : Pt m') (u : Pt m) :
    (liftPart V σ o w).point (liftIndex σ u) = slicePoint V σ (o.point u) w := by
  funext i
  show Fin.append ((Groups.head (restrict V σ)).point o.base) w (σ.symm i) +
      ((V.step * o.step : ℕ) : ℤ) * Fin.append u (0 : Pt m') (σ.symm i) =
    Fin.append ((Groups.head (restrict V σ)).point (o.point u)) w (σ.symm i)
  generalize σ.symm i = t
  cases t using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    show V.base (σ (Fin.castAdd m' j)) + (V.step : ℤ) * o.base j +
        ((V.step * o.step : ℕ) : ℤ) * u j =
      V.base (σ (Fin.castAdd m' j)) + (V.step : ℤ) * (o.base j + (o.step : ℤ) * u j)
    push_cast
    ring
  | right j =>
    simp only [Fin.append_right,Pi.zero_apply,mul_zero,add_zero]

lemma liftPart_sites (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (o : Progressions m)
    (w : Pt m') :
    (liftPart V σ o w).box.sites = o.box.sites.image (liftIndex σ) := by
  ext t
  rw [mem_image,Box.mem]
  constructor
  · intro ht
    refine ⟨fun j => t (σ (Fin.castAdd m' j)),(Box.mem _ _).mpr fun j => ?_,?_⟩
    · have h := ht (σ (Fin.castAdd m' j))
      change _ ∧ t (σ (Fin.castAdd m' j)) <
        ((Fin.append o.len (fun _ : Fin m' => (1:ℕ))
          (σ.symm (σ (Fin.castAdd m' j))) : ℕ) : ℤ) at h
      rw [Equiv.symm_apply_apply,Fin.append_left] at h
      exact h
    · funext i
      obtain ⟨s,rfl⟩ := σ.surjective i
      show Fin.append (fun j => t (σ (Fin.castAdd m' j))) (0 : Pt m') (σ.symm (σ s)) = t (σ s)
      rw [Equiv.symm_apply_apply]
      cases s using Fin.addCases with
      | left j => rw [Fin.append_left]
      | right j =>
        rw [Fin.append_right]
        have h := ht (σ (Fin.natAdd m j))
        change _ ∧ t (σ (Fin.natAdd m j)) <
          ((Fin.append o.len (fun _ : Fin m' => (1:ℕ))
            (σ.symm (σ (Fin.natAdd m j))) : ℕ) : ℤ) at h
        rw [Equiv.symm_apply_apply,Fin.append_right] at h
        show (0:ℤ) = t (σ (Fin.natAdd m j))
        have h2 : t (σ (Fin.natAdd m j)) < 1 := by exact_mod_cast h.2
        linarith only [h.1,h2]
  · rintro ⟨u,hu,rfl⟩ i
    show 0 ≤ Fin.append u (0 : Pt m') (σ.symm i) ∧ Fin.append u (0 : Pt m') (σ.symm i) <
      ((Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm i) : ℕ) : ℤ)
    generalize σ.symm i = s
    cases s using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      exact (Box.mem _ _).mp hu j
    | right j =>
      rw [Fin.append_right,Fin.append_right]
      exact ⟨le_rfl,by norm_num⟩

/-- The points of the lifted part are the slice points of the part. -/
lemma liftPart_support (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (o : Progressions m)
    (w : Pt m') :
    (liftPart V σ o w).support = o.support.image (fun y => slicePoint V σ y w) := by
  rw [← (liftPart V σ o w).image_point,liftPart_sites,image_image,← o.image_point,image_image]
  congr 1
  funext u
  exact liftPart_point V σ o w u

lemma slicePoint_inj (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (w : Pt m') :
    Function.Injective (fun y : Pt m => slicePoint V σ y w) := by
  intro y y' h
  have h' : slicePoint V σ y w = slicePoint V σ y' w := h
  have h1 : slicePoint V σ y w ∘ σ = slicePoint V σ y' w ∘ σ := by rw [h']
  rw [slicePoint_comp,slicePoint_comp] at h1
  apply (Groups.head (restrict V σ)).inj_point
  funext j
  have h2 := congrFun h1 (Fin.castAdd m' j)
  simp only [Fin.append_left] at h2
  exact h2

/-- A mean over the lifted part is the mean over the part. -/
lemma cavg_liftPart (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (o : Progressions m)
    (w : Pt m') (F : Pt N → ℂ) :
    cavg (liftPart V σ o w).support F = cavg o.support (fun y => F (slicePoint V σ y w)) := by
  rw [liftPart_support,cavg,cavg,card_image_of_injective _ (slicePoint_inj V σ w),
    sum_image (slicePoint_inj V σ w).injOn]

/-- The lifted part of a slice of a slice is a slice of the whole box, when
the frozen sides of the box are at most `exp b`. -/
theorem liftPart_slice {I : Box} (V : Progressions I.n) (σ : Fin (m + m') ≃ Fin I.n)
    {o : Progressions m} {w : Pt m'} {b₀ b₁ b : ℝ}
    (hV : DI.Slice b₀ I V) (ho : DI.Slice b₁ (Groups.head (restrict V σ)).box o)
    (hw : w ∈ (Groups.tail (restrict V σ)).support)
    (hfro : ∀ t : Fin m', (I.H (σ (Fin.natAdd m t)) : ℝ) ≤ exp b)
    (hb : b₀ + b₁ ≤ b) : DI.Slice b I (liftPart V σ o w) := by
  refine ⟨fun z hz => ?_,?_,fun i => ?_⟩
  · rw [liftPart_support] at hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hV.subset (slicePoint_mem V σ (ho.subset hy) hw)
  · show ((V.step * o.step : ℕ) : ℝ) ≤ exp b
    push_cast
    refine (mul_le_mul hV.step ho.step (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr hb
  · obtain ⟨t,rfl⟩ := σ.surjective i
    show (I.H (σ t) : ℝ) * exp (-b) ≤
      ((Fin.append o.len (fun _ : Fin m' => (1:ℕ)) (σ.symm (σ t)) : ℕ) : ℝ)
    rw [Equiv.symm_apply_apply]
    cases t using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      have h1 := hV.length (σ (Fin.castAdd m' j))
      have h2 : ((V.len (σ (Fin.castAdd m' j)) : ℕ) : ℝ) * exp (-b₁) ≤ o.len j := ho.length j
      have e : exp (-b) ≤ exp (-b₀) * exp (-b₁) := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith only [hb])
      calc (I.H (σ (Fin.castAdd m' j)) : ℝ) * exp (-b)
          ≤ (I.H (σ (Fin.castAdd m' j)) : ℝ) * (exp (-b₀) * exp (-b₁)) :=
            mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
        _ = ((I.H (σ (Fin.castAdd m' j)) : ℝ) * exp (-b₀)) * exp (-b₁) := by ring
        _ ≤ (V.len (σ (Fin.castAdd m' j)) : ℝ) * exp (-b₁) :=
            mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ ≤ o.len j := h2
    | right j =>
      rw [Fin.append_right,Nat.cast_one]
      calc (I.H (σ (Fin.natAdd m j)) : ℝ) * exp (-b)
          ≤ exp b * exp (-b) := mul_le_mul_of_nonneg_right (hfro j) (exp_pos _).le
        _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]

end DX
end FourTerm
