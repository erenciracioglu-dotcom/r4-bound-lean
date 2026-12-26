module

public import FourTermBound.DVXWindowPoints

@[expose] public section

/-!
# One slice of a progression with a large mean

Written by Claude (step C6 for `SampleContacts`; DS section 4, "For each
fixed z on the slice"). The support of a progression in kept and frozen
variables is a product. If a real function has a mean above `x` on the
whole support, then for one value `w` of the frozen variables its mean over
the box of the kept indices, at the points with frozen value `w`, is above
`x`. The points of such a slice (`slicePoint`) are in the support, their
kept index is the index, and their frozen offset is `w` minus the base.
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

lemma avg_exists {α : Type} {s : Finset α} (hs : s.Nonempty) {g : α → ℝ} {x : ℝ}
    (h : x < avg s g) : ∃ i ∈ s, x < g i := by
  by_contra hcon
  have hle : ∀ i ∈ s, g i ≤ x := fun i hi => le_of_not_gt fun hgt => hcon ⟨i,hi,hgt⟩
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h1 : ∑ i ∈ s, g i ≤ ∑ _i ∈ s, x := Finset.sum_le_sum hle
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have h2 : avg s g ≤ x := by
    unfold avg
    rw [div_le_iff₀ hc]
    linarith only [h1]
  exact absurd h (not_lt.mpr h2)

lemma avg_comm {α γ : Type} (A₁ : Finset α) (A₂ : Finset γ) (g : α → γ → ℝ) :
    avg A₁ (fun x => avg A₂ (g x)) = avg A₂ (fun y => avg A₁ (fun x => g x y)) := by
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm,div_div,div_div,mul_comm]

/-- A mean over a progression, after a renaming of the variables. -/
lemma avg_restrict (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (g : Pt N → ℝ) :
    avg V.support g = avg (restrict V σ).support (fun z => g (z ∘ σ.symm)) := by
  have himg : (restrict V σ).support = V.support.image (fun z : Pt N => z ∘ σ) := by
    ext z
    rw [mem_image,Progressions.mem_support]
    constructor
    · intro hz
      refine ⟨z ∘ σ.symm,(V.mem_support _).mpr fun i => ?_,?_⟩
      · have h : z (σ.symm i) ∈ V.axis (σ (σ.symm i)) := hz (σ.symm i)
        rw [Equiv.apply_symm_apply] at h
        exact h
      · funext t
        show z (σ.symm (σ t)) = z t
        rw [Equiv.symm_apply_apply]
    · rintro ⟨x,hx,rfl⟩ i
      exact (V.mem_support x).mp hx (σ i)
  have hinj : Function.Injective (fun z : Pt N => z ∘ σ) := by
    intro x y h
    funext i
    have h1 : x (σ (σ.symm i)) = y (σ (σ.symm i)) := congrFun h (σ.symm i)
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  rw [himg,avg,avg,card_image_of_injective _ hinj,sum_image hinj.injOn]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  show g z = g ((z ∘ σ) ∘ σ.symm)
  congr 1
  funext t
  show z t = z (σ (σ.symm t))
  rw [Equiv.apply_symm_apply]

/-- A mean over the support of a progression as a mean over its box of
indices. -/
lemma avg_point (W : Progressions m) (g : Pt m → ℝ) :
    avg W.support g = avg W.box.sites (fun v => g (W.point v)) := by
  rw [← W.image_point,avg,avg,card_image_of_injective _ W.inj_point,
    sum_image W.inj_point.injOn]

/-- The point with kept index `v` and frozen value `w`. -/
def slicePoint (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (v : Pt m) (w : Pt m') :
    Pt N :=
  (Fin.append ((Groups.head (restrict V σ)).point v) w) ∘ σ.symm

/-- One slice with a large mean. -/
theorem slice_pick (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (g : Pt N → ℝ)
    {x : ℝ} (h : x < avg V.support g) :
    ∃ w ∈ (Groups.tail (restrict V σ)).support,
      x < avg (Groups.head (restrict V σ)).box.sites (fun v => g (slicePoint V σ v w)) := by
  rw [avg_restrict V σ g,Groups.split (restrict V σ),avg_comm] at h
  obtain ⟨w,hw,hx⟩ := avg_exists (Groups.tail (restrict V σ)).present h
  refine ⟨w,hw,?_⟩
  rw [avg_point (Groups.head (restrict V σ))] at hx
  exact hx

lemma slicePoint_mem (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {v : Pt m}
    (hv : v ∈ (Groups.head (restrict V σ)).box.sites) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) : slicePoint V σ v w ∈ V.support := by
  have h1 : (Groups.head (restrict V σ)).point v ∈ (Groups.head (restrict V σ)).support := by
    rw [← (Groups.head (restrict V σ)).image_point]
    exact Finset.mem_image_of_mem _ hv
  have h2 := (Groups.append_mem (restrict V σ) _ _).mpr ⟨h1,hw⟩
  rw [Progressions.mem_support] at h2 ⊢
  intro i
  have h3 := h2 (σ.symm i)
  have e : (restrict V σ).axis (σ.symm i) = V.axis i := by
    show V.axis (σ (σ.symm i)) = V.axis i
    rw [Equiv.apply_symm_apply]
  rw [e] at h3
  exact h3

lemma slicePoint_comp (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (v : Pt m)
    (w : Pt m') :
    slicePoint V σ v w ∘ σ = Fin.append ((Groups.head (restrict V σ)).point v) w := by
  funext t
  show Fin.append ((Groups.head (restrict V σ)).point v) w (σ.symm (σ t)) = _
  rw [Equiv.symm_apply_apply]

lemma keptIndex_slice (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {v : Pt m}
    (hv : v ∈ (Groups.head (restrict V σ)).box.sites) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) :
    keptIndex V σ (slicePoint V σ v w) = v := by
  have hd := decode V σ (slicePoint_mem V σ hv hw)
  rw [slicePoint_comp] at hd
  apply (Groups.head (restrict V σ)).inj_point
  funext j
  have h := congrFun hd (Fin.castAdd m' j)
  simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero] at h
  exact h

lemma frozenOffset_slice (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {v : Pt m}
    (hv : v ∈ (Groups.head (restrict V σ)).box.sites) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) :
    frozenOffset V σ (slicePoint V σ v w) = w - (Groups.tail (restrict V σ)).base := by
  have hd := decode V σ (slicePoint_mem V σ hv hw)
  rw [slicePoint_comp] at hd
  funext t
  have h := congrFun hd (Fin.natAdd m t)
  simp only [Pi.add_apply,Fin.append_right] at h
  show frozenOffset V σ (slicePoint V σ v w) t = w t - (Groups.tail (restrict V σ)).base t
  linarith only [h]

end DX
end FourTerm
