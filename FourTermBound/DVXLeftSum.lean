module

public import FourTermBound.DVXCellTest
public import FourTermBound.DVXInverseTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {d : ℕ} {V : Matrix (Fin d) (Fin J.n) ℤ} {m : Fin d → ℕ} {c : Pt J.n}
  {ρ : ℝ}

/-- A sum over the padded group of a function that vanishes off a
progression is a sum over the box of the progression. -/
lemma wide_support {f : Pt J.n → ℝ} (hρ : ρ ≤ 8) (hp : Progression.Proper J V m)
    (hzero : ∀ x, (∀ v ∈ Progression.box m ρ, pad J x ≠ Progression.point J V c v) → f x = 0)
    {a : Padded J → Pt J.n} (ha : ∀ z, pad J (a z) = z) (W : Padded J → ℝ) :
    ∑ z, W z * f (a z) = ∑ v ∈ Progression.box m ρ,
      W (Progression.point J V c v) * f (a (Progression.point J V c v)) := by
  have hs : ∑ z, W z * f (a z) =
      ∑ z ∈ (Progression.box m ρ).image (Progression.point J V c), W z * f (a z) := by
    symm
    apply sum_subset (subset_univ _)
    intro z _ hz
    rw [hzero,mul_zero]
    intro v hv he
    rw [ha] at he
    exact hz (mem_image.mpr ⟨v,hv,he.symm⟩)
  rw [hs,sum_image (hp.image hρ c)]

lemma sum_shift_padded (u : Padded J) (g : Padded J → ℝ) :
    ∑ s, g s = ∑ z, g (z - u) :=
  (Equiv.sum_comp (Equiv.subRight u) g).symm

/-- The sum, over all translations `s` in the padded group, of a weight
times a function of window form read at the representative of `y`
translated by `s`: only the translations that put `y` on a point `v` of
the progression remain, one for each `v`. -/
theorem left_sum {f w : Pt J.n → ℝ} {φ : Pt d → ℝ} (hρ : ρ ≤ 8)
    (hp : Progression.Proper J V m)
    (hval : ∀ x v, v ∈ Progression.box m ρ → pad J x = Progression.point J V c v →
      f x = w x * φ v)
    (hzero : ∀ x, (∀ v ∈ Progression.box m ρ, pad J x ≠ Progression.point J V c v) → f x = 0)
    (y : Residue J) (G : Padded J → ℝ) :
    ∑ s, G s * f (read J y + sect J s) = ∑ v ∈ Progression.box m ρ,
      G (Progression.point J V c v - pad J (read J y)) *
        (w (read J y + sect J (Progression.point J V c v - pad J (read J y))) * φ v) := by
  have ha : ∀ z : Padded J, pad J (read J y + sect J (z - pad J (read J y))) = z := by
    intro z
    rw [map_add,pad_sect]
    abel
  rw [sum_shift_padded (pad J (read J y)) (fun s => G s * f (read J y + sect J s)),
    wide_support hρ hp hzero (a := fun z => read J y + sect J (z - pad J (read J y))) ha
      (fun z => G (z - pad J (read J y)))]
  apply sum_congr rfl
  intro v hv
  rw [hval _ v hv (ha _)]

end DX
end FourTerm
