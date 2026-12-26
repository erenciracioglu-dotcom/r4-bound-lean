module

public import FourTermBound.DVXFreezePiece
public import FourTermBound.DVSliceGroups
public import FourTermBound.DVReindex
public import FourTermBound.DVDNExtractFrame
public import FourTermBound.DVQuadraticSampling

@[expose] public section

/-!
# The path of a sample in the long variables of a progression

Written by Claude (step C4 for `SampleContacts`). The parameter of a chart is
`Fin.append r w` with `r` in the long variables and `w` in the actual ones. For
a progression in the parameter variables, a sample and a fixed actual part,
the long part of the progression is the image of a box under an affine map,
and the sample along it is a path in the sense of DH. A mean over the
progression is dominated by a mean over that box for one fixed actual part.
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

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}
variable {A : Chart p w U}

/-- Some point carries at least the norm of the complex mean. -/
lemma cavg_pick {α : Type} (s : Finset α) (hs : s.Nonempty) (G : α → ℂ) :
    ∃ x ∈ s, ‖cavg s G‖ ≤ ‖G x‖ := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  apply Finset.exists_le_of_sum_le hs
  rw [Finset.sum_const,nsmul_eq_mul,cavg_norm,mul_div_cancel₀ _ hc.ne']
  exact norm_sum_le _ _

/-- A complex mean over a progression in two groups of variables, with the
second group outside. -/
lemma cavg_split {n m : ℕ} (V : Progressions (n+m)) (g : Pt (n+m) → ℂ) :
    cavg V.support g =
      cavg (tail V).support (fun y => cavg (head V).support
        (fun x => g (Fin.append x y))) := by
  rw [join_all V]
  simp only [cavg,sum_image joined_inj.injOn,card_image_of_injective _ joined_inj,
    card_product,Nat.cast_mul,Complex.ofReal_mul,sum_product_right,joined]
  rw [← sum_div,div_div]

/-- The path of a sample along the long part `W` of a progression, with the
actual part fixed at `w₀`. -/
def longPath (R : Spatial A) (W : Progressions A.longs) (w₀ : Pt A.actual) :
    DI.Sample.Path I.n A.longs :=
  (fun i j => (W.step:ℤ) * R.col i (Fin.castAdd A.actual j),
    R.site (Fin.append W.base w₀))

lemma site_longPath (R : Spatial A) (W : Progressions A.longs) (w₀ : Pt A.actual)
    (y : Pt A.longs) :
    site (longPath R W w₀) y = R.site (Fin.append (W.point y) w₀) := by
  funext i
  have e1 : R.site (Fin.append (W.point y) w₀) i =
      R.base i + ∑ t : Fin (A.longs + A.actual),
        R.col i t * (Fin.append (W.point y) w₀) t := rfl
  have e2 : R.site (Fin.append W.base w₀) i =
      R.base i + ∑ t : Fin (A.longs + A.actual),
        R.col i t * (Fin.append W.base w₀) t := rfl
  have e3 : site (longPath R W w₀) y i =
      R.site (Fin.append W.base w₀) i +
        ∑ j, y j * ((W.step:ℤ) * R.col i (Fin.castAdd A.actual j)) := rfl
  rw [e3,e1,e2,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Progressions.point]
  have e4 : ∑ j : Fin A.longs, R.col i (Fin.castAdd A.actual j) *
        (W.base j + (W.step:ℤ) * y j) =
      ∑ j : Fin A.longs, R.col i (Fin.castAdd A.actual j) * W.base j +
        ∑ j, y j * ((W.step:ℤ) * R.col i (Fin.castAdd A.actual j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e4]
  ring

/-- An orbit on the parameter variables along the long part `W` of a
progression, with the actual part fixed at `w₀`. -/
def longOrbit {d' k' : ℕ} (g : Orbit (A.longs + A.actual) d' k')
    (W : Progressions A.longs) (w₀ : Pt A.actual) : Orbit A.longs d' k' where
  X y := g.X (Fin.append (W.point y) w₀)
  Z y := g.Z (Fin.append (W.point y) w₀)
  aff j := (g.aff j).substitute (fun i => by
    cases i using Fin.addCases with
    | left t => simpa only [Fin.append_left] using W.affine t
    | right t => simpa only [Fin.append_right] using
        Affine.const (n:=A.longs) (w₀ t : ℝ))
  quad j := (g.quad j).substitute (fun i => by
    cases i using Fin.addCases with
    | left t => simpa only [Fin.append_left] using W.affine t
    | right t => simpa only [Fin.append_right] using
        Affine.const (n:=A.longs) (w₀ t : ℝ))

/-- A mean, over a progression in the parameter variables, of a term along a
sample times a function of the parameter is dominated by the probe average
over the box of the long part, along the long path, for one fixed actual
part. -/
theorem long_restrict (R : Spatial A) (V : Progressions (A.longs + A.actual))
    (H : DG.Term I.n) (χ : Pt (A.longs + A.actual) → ℂ) :
    ∃ w₀ ∈ (tail V).support,
      ‖cavg V.support (fun z => H.value (R.site z) * χ z)‖ ≤
        ‖DG.probeAverage (head V).box H.value (longPath R (head V) w₀)
          (fun y => χ (Fin.append ((head V).point y) w₀))‖ := by
  rw [cavg_split]
  obtain ⟨w₀,hw,hle⟩ := cavg_pick (tail V).support (tail V).present
    (fun y => cavg (head V).support
      (fun x => H.value (R.site (Fin.append x y)) * χ (Fin.append x y)))
  refine ⟨w₀,hw,hle.trans (le_of_eq ?_)⟩
  rw [Progressions.average]
  unfold DG.probeAverage
  congr 1
  exact cavg.congr fun y _ => by rw [site_longPath]

end DX
end FourTerm
