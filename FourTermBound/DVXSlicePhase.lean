module

public import FourTermBound.DVXSlicePull

@[expose] public section

/-!
# The phase of a row on one slice, as a phase in all variables

Written by Claude (step C6 for `SampleContacts`; DS section 4, formula (6):
"with local test the displayed affine phase in v"). On one slice of a
window the stacked variable is affine in the kept index, so the phase of a
row `u` there is, up to a constant of modulus one, a linear phase in the
variables of the whole box (`window_phase`). This is the phase that the
models for the actual sampling rule take as local test, and it has the form
that `piece_strong` asks for.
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

/-- The row value of a constant plus a combination of slopes. -/
lemma rowValue_affine {D M : ℕ} (u : Pt D) (c : Vec D) (a : Fin M → ℝ) (s : Fin M → Vec D) :
    rowValue u (c + ∑ j, a j • s j) = rowValue u c + ∑ j, a j * rowValue u (s j) := by
  unfold rowValue
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The frequency in all variables of a linear phase in the kept indices. -/
def liftFreq (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (s : Fin m → ℝ) : Fin N → ℝ :=
  fun i => Fin.append (fun j => s j / (V.step : ℝ)) (fun _ : Fin m' => (0:ℝ)) (σ.symm i)

lemma liftFreq_slice (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (s : Fin m → ℝ)
    (v : Pt m) (w : Pt m') :
    ∑ i, liftFreq V σ s i * (slicePoint V σ v w i : ℝ) =
      ∑ j, s j / (V.step : ℝ) * (V.base (σ (Fin.castAdd m' j)) : ℝ) +
        ∑ j, (v j : ℝ) * s j := by
  have hs : (V.step : ℝ) ≠ 0 := by exact_mod_cast V.positive.ne'
  have e1 : ∀ j : Fin m, liftFreq V σ s (σ (Fin.castAdd m' j)) *
      (slicePoint V σ v w (σ (Fin.castAdd m' j)) : ℝ) =
      s j / (V.step : ℝ) * (V.base (σ (Fin.castAdd m' j)) : ℝ) + (v j : ℝ) * s j := by
    intro j
    show Fin.append (fun j => s j / (V.step : ℝ)) (fun _ : Fin m' => (0:ℝ))
        (σ.symm (σ (Fin.castAdd m' j))) *
      ((Fin.append ((Groups.head (restrict V σ)).point v) w
        (σ.symm (σ (Fin.castAdd m' j))) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply,Fin.append_left,Fin.append_left]
    show s j / (V.step : ℝ) *
      ((V.base (σ (Fin.castAdd m' j)) + (V.step : ℤ) * v j : ℤ) : ℝ) = _
    push_cast
    rw [mul_add]
    congr 1
    rw [← mul_assoc,div_mul_cancel₀ _ hs,mul_comm]
  have e2 : ∀ t : Fin m', liftFreq V σ s (σ (Fin.natAdd m t)) *
      (slicePoint V σ v w (σ (Fin.natAdd m t)) : ℝ) = 0 := by
    intro t
    show Fin.append (fun j => s j / (V.step : ℝ)) (fun _ : Fin m' => (0:ℝ))
        (σ.symm (σ (Fin.natAdd m t))) * _ = 0
    rw [Equiv.symm_apply_apply,Fin.append_right,zero_mul]
  rw [← Equiv.sum_comp σ,Fin.sum_univ_add,Finset.sum_congr rfl (fun j _ => e1 j),
    Finset.sum_congr rfl (fun t _ => e2 t),Finset.sum_add_distrib,Finset.sum_const_zero,
    add_zero]

/-- An affine phase in the kept indices is, on a slice, a constant times a
linear phase in all variables. -/
lemma phase_of_affine (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (s : Fin m → ℝ)
    (c₀ : ℝ) (w : Pt m') :
    ∃ (χ : Pt N → ℂ) (κ : ℂ), Phase N χ ∧ ‖κ‖ = 1 ∧
      ∀ v : Pt m, χ (slicePoint V σ v w) = κ * wave (c₀ + ∑ j, (v j : ℝ) * s j) := by
  refine ⟨fun z => wave (∑ i, liftFreq V σ s i * (z i : ℝ)),
    wave (∑ j, s j / (V.step : ℝ) * (V.base (σ (Fin.castAdd m' j)) : ℝ) - c₀),
    ⟨_,fun x => rfl⟩,wave.norm _,fun v => ?_⟩
  show wave (∑ i, liftFreq V σ s i * (slicePoint V σ v w i : ℝ)) = _
  rw [liftFreq_slice,← wave.add]
  congr 1
  ring

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N}
  (T₀ : DH.Top F H₀ (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))

/-- The row value of the stacked variable on one slice is affine in the
kept index. -/
lemma window_row_affine (u : Pt (d + k * (m' + 1))) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) {v : Pt m}
    (hv : v ∈ (Groups.head (restrict V σ)).box.sites) :
    rowValue u (windowVar σ V T₀ (slicePoint V σ v w)) =
      rowValue u (topVar (topShift T₀) 0 (w - (Groups.tail (restrict V σ)).base)) +
        ∑ j, (v j : ℝ) * rowValue u (stackSlope F.G (topRounded (topShift T₀))
          (topComposed (topShift T₀)) q (topShift T₀).θ j) := by
  show rowValue u (topVar (topShift T₀) (keptIndex V σ (slicePoint V σ v w))
    (frozenOffset V σ (slicePoint V σ v w))) = _
  rw [keptIndex_slice V σ hv hw,frozenOffset_slice V σ hv hw,topVar_affine,rowValue_affine]

/-- DS (6), the local test: on one slice the phase of a row is a constant
of modulus one times a linear phase in all variables. -/
theorem window_phase (u : Pt (d + k * (m' + 1))) {w : Pt m'}
    (hw : w ∈ (Groups.tail (restrict V σ)).support) :
    ∃ (χ : Pt N → ℂ) (κ : ℂ), Phase N χ ∧ ‖κ‖ = 1 ∧
      ∀ v ∈ (Groups.head (restrict V σ)).box.sites,
        χ (slicePoint V σ v w) =
          κ * wave (rowValue u (windowVar σ V T₀ (slicePoint V σ v w))) := by
  obtain ⟨χ,κ,hχ,hκ,h⟩ := phase_of_affine V σ
    (fun j => rowValue u (stackSlope F.G (topRounded (topShift T₀))
      (topComposed (topShift T₀)) q (topShift T₀).θ j))
    (rowValue u (topVar (topShift T₀) 0 (w - (Groups.tail (restrict V σ)).base))) w
  refine ⟨χ,κ,hχ,hκ,fun v hv => ?_⟩
  rw [h v,window_row_affine σ V T₀ u hw hv]

end window

end DX
end FourTerm
