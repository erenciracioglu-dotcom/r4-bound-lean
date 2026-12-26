module

public import FourTermBound.DVXSliceStrong
public import FourTermBound.DVPhaseOne

@[expose] public section

/-!
# The phase of a row with a partner frequency, as an affine function

Written by Claude (step C6 for `SampleContacts`; DS section 4, between
formula (7) and "For each selected row the geometric sum bound on (7) says
..."). The stacked variable of a window splits into a part that is linear
in the kept index (`windowLin`) and a part that depends on the frozen
variables only (`windowConst`). On one slice, the phase of a row plus a
partner frequency in the site variables is the restriction to the box of an
explicit affine function of the kept index (`rowAffine`); its slopes do not
depend on the slice. `window_strong_affine` is `window_strong` for this
affine function, so Astra's `Phase.parts` applies to it.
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

variable {n m m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)}

/-- A frequency in the site variables, pulled back to the variables of the box. -/
def pullFreq (Φ : AffSite n N) (ξ : Fin n → ℝ) : Fin N → ℝ :=
  fun t => ∑ i, ξ i * (Φ.col i t : ℝ)

lemma dot_eval (Φ : AffSite n N) (ξ : Fin n → ℝ) (z : Pt N) :
    ∑ i, ξ i * (Φ.eval z i : ℝ) =
      ∑ i, ξ i * (Φ.base i : ℝ) + ∑ t, pullFreq Φ ξ t * (z t : ℝ) := by
  have e : ∀ i, ξ i * (Φ.eval z i : ℝ) =
      ξ i * (Φ.base i : ℝ) + ∑ t, ξ i * (Φ.col i t : ℝ) * (z t : ℝ) := by
    intro i
    show ξ i * ((Φ.base i + ∑ t, Φ.col i t * z t : ℤ) : ℝ) = _
    push_cast
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl (fun i _ => e i),Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold pullFreq
  rw [Finset.sum_mul]

/-- A linear form in all variables at a point of a slice. -/
lemma lin_slicePoint (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (η : Fin N → ℝ)
    (v : Pt m) (zz : Pt m') :
    ∑ t, η t * (slicePoint V σ v zz t : ℝ) =
      ∑ l, η (σ (Fin.castAdd m' l)) * (V.base (σ (Fin.castAdd m' l)) : ℝ) +
        ∑ l, (v l : ℝ) * ((V.step : ℝ) * η (σ (Fin.castAdd m' l))) +
        ∑ t, η (σ (Fin.natAdd m t)) * (zz t : ℝ) := by
  have e1 : ∀ l : Fin m, η (σ (Fin.castAdd m' l)) *
      (slicePoint V σ v zz (σ (Fin.castAdd m' l)) : ℝ) =
      η (σ (Fin.castAdd m' l)) * (V.base (σ (Fin.castAdd m' l)) : ℝ) +
        (v l : ℝ) * ((V.step : ℝ) * η (σ (Fin.castAdd m' l))) := by
    intro l
    show η (σ (Fin.castAdd m' l)) *
      ((Fin.append ((Groups.head (restrict V σ)).point v) zz
        (σ.symm (σ (Fin.castAdd m' l))) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply,Fin.append_left]
    show η (σ (Fin.castAdd m' l)) *
      ((V.base (σ (Fin.castAdd m' l)) + (V.step : ℤ) * v l : ℤ) : ℝ) = _
    push_cast
    ring
  have e2 : ∀ t : Fin m', η (σ (Fin.natAdd m t)) *
      (slicePoint V σ v zz (σ (Fin.natAdd m t)) : ℝ) =
      η (σ (Fin.natAdd m t)) * (zz t : ℝ) := by
    intro t
    show η (σ (Fin.natAdd m t)) *
      ((Fin.append ((Groups.head (restrict V σ)).point v) zz
        (σ.symm (σ (Fin.natAdd m t))) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply,Fin.append_right]
  rw [← Equiv.sum_comp σ,Fin.sum_univ_add,Finset.sum_congr rfl (fun l _ => e1 l),
    Finset.sum_congr rfl (fun t _ => e2 t),Finset.sum_add_distrib]

/-- A point of a progression is the slice point of its kept index at its
frozen value. -/
lemma point_slice (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {y : Pt N}
    (hy : y ∈ V.support) :
    y = slicePoint V σ (keptIndex V σ y)
      ((Groups.tail (restrict V σ)).base + frozenOffset V σ y) := by
  have hd := decode V σ hy
  funext i
  obtain ⟨t,rfl⟩ := σ.surjective i
  have h := congrFun hd t
  show y (σ t) = Fin.append ((Groups.head (restrict V σ)).point (keptIndex V σ y))
    ((Groups.tail (restrict V σ)).base + frozenOffset V σ y) (σ.symm (σ t))
  rw [Equiv.symm_apply_apply]
  cases t using Fin.addCases with
  | left l =>
    simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero,
      Function.comp_apply] at h
    rw [Fin.append_left]
    exact h.symm
  | right t' =>
    simp only [Pi.add_apply,Fin.append_right,Function.comp_apply] at h
    rw [Fin.append_right]
    show y (σ (Fin.natAdd m t')) =
      (Groups.tail (restrict V σ)).base t' + frozenOffset V σ y t'
    linarith only [h]

lemma strong_congr {J : Box} {L : ℝ} {f f' : Pt J.n → ℝ}
    (h : ∀ x ∈ J.sites, f x = f' x) (hs : Phase.Strong J L f) : Phase.Strong J L f' := by
  obtain ⟨Vk,hV,hb⟩ := hs
  have e : cavg Vk.support (fun x => wave (f x)) = cavg Vk.support (fun x => wave (f' x)) := by
    apply cavg.congr
    intro x hx
    rw [h x (hV.subset hx)]
  rw [e] at hb
  exact ⟨Vk,hV,hb⟩

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N}
  (T₀ : DH.Top F H₀ (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))

/-- The slope of the stacked variable in one kept index. -/
def windowSlope (l : Fin m) : Vec (d + k * (m' + 1)) :=
  stackSlope F.G (topRounded (topShift T₀)) (topComposed (topShift T₀)) q (topShift T₀).θ l

/-- The part of the stacked variable that depends on the frozen variables only. -/
def windowConst (y : Pt N) : Vec (d + k * (m' + 1)) :=
  topVar (topShift T₀) 0 (frozenOffset V σ y)

/-- The part of the stacked variable that is linear in the kept index. -/
def windowLin (y : Pt N) : Vec (d + k * (m' + 1)) :=
  ∑ l, (keptIndex V σ y l : ℝ) • windowSlope σ V T₀ l

lemma windowVar_split (y : Pt N) :
    windowVar σ V T₀ y = windowLin σ V T₀ y + windowConst σ V T₀ y := by
  show topVar (topShift T₀) (keptIndex V σ y) (frozenOffset V σ y) = _
  rw [topVar_affine]
  exact add_comm _ _

/-- The phase of a row `u` with a partner frequency `ξ` on the slice at `w`,
as an affine function of the kept index. -/
def rowAffine (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) (w : Pt m') (v : Pt m) : ℝ :=
  ∑ t, ξ t * (Φ.eval (slicePoint V σ v w) t : ℝ) +
    (rowValue u (topVar (topShift T₀) 0 (w - (Groups.tail (restrict V σ)).base)) +
      ∑ l, (v l : ℝ) * rowValue u (windowSlope σ V T₀ l))

lemma rowAffine_eq (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) {v : Pt m}
    (hv : v ∈ (Groups.head (restrict V σ)).box.sites) :
    ∑ t, ξ t * (Φ.eval (slicePoint V σ v w) t : ℝ) +
        rowValue u (windowVar σ V T₀ (slicePoint V σ v w)) =
      rowAffine σ V T₀ u ξ w v := by
  rw [window_row_affine σ V T₀ u hw hv]
  rfl

/-- The slope of `rowAffine` in one kept index; it does not depend on the slice. -/
def rowSlope (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) (l : Fin m) : ℝ :=
  rowValue u (windowSlope σ V T₀ l) + (V.step : ℝ) * pullFreq Φ ξ (σ (Fin.castAdd m' l))

/-- The value of `rowAffine` at the kept index zero. -/
def rowBase (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) (w : Pt m') : ℝ :=
  ∑ i, ξ i * (Φ.base i : ℝ) +
    ∑ l, pullFreq Φ ξ (σ (Fin.castAdd m' l)) * (V.base (σ (Fin.castAdd m' l)) : ℝ) +
    ∑ t, pullFreq Φ ξ (σ (Fin.natAdd m t)) * (w t : ℝ) +
    rowValue u (topVar (topShift T₀) 0 (w - (Groups.tail (restrict V σ)).base))

lemma rowAffine_formula (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) (w : Pt m')
    (v : Pt m) :
    rowAffine σ V T₀ u ξ w v =
      rowBase σ V T₀ u ξ w + ∑ l, rowSlope σ V T₀ u ξ l * (v l : ℝ) := by
  have e : ∑ l, rowSlope σ V T₀ u ξ l * (v l : ℝ) =
      ∑ l, (v l : ℝ) * rowValue u (windowSlope σ V T₀ l) +
        ∑ l, (v l : ℝ) * ((V.step : ℝ) * pullFreq Φ ξ (σ (Fin.castAdd m' l))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold rowSlope
    ring
  unfold rowAffine rowBase
  rw [dot_eval,lin_slicePoint,e]
  ring

lemma rowAffine_affine (u : Pt (d + k * (m' + 1))) (ξ : Fin n → ℝ) (w : Pt m') :
    FourTerm.Affine (rowAffine σ V T₀ u ξ w) :=
  ⟨rowBase σ V T₀ u ξ w,rowSlope σ V T₀ u ξ,
    funext fun v => rowAffine_formula σ V T₀ u ξ w v⟩

end window

end DX
end FourTerm
