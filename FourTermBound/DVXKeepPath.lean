module

public import FourTermBound.DVXLongPath

@[expose] public section

/-!
# Kept and frozen variables: the general form of the long path

Written by Claude (step C4 for `SampleContacts`; DS section 2, "Declare every
parameter axis with log T_i < R^500 short ... specialize all z to one value by
averaging"). The variables that are kept are not a block of the chart: they
are the long ones, wherever they stand. So the path, the orbit and the
restriction of `DVXLongPath` are stated here for an integer affine map on
`m + m'` variables, the first `m` kept and the last `m'` frozen, together
with the renaming of variables that brings the kept ones to the front.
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

variable {n N m m' : ℕ}

/-- An integer affine map from parameter variables to sites. -/
structure AffSite (n N : ℕ) where
  base : Pt n
  col : Fin n → Fin N → ℤ

namespace AffSite

def eval (Φ : AffSite n N) (z : Pt N) : Pt n :=
  fun i => Φ.base i + ∑ t, Φ.col i t * z t

/-- The same map after a renaming of the variables. -/
def perm (Φ : AffSite n N) (σ : Fin (m + m') ≃ Fin N) : AffSite n (m + m') :=
  ⟨Φ.base,fun i t => Φ.col i (σ t)⟩

lemma eval_perm (Φ : AffSite n N) (σ : Fin (m + m') ≃ Fin N) (z : Pt (m + m')) :
    (Φ.perm σ).eval z = Φ.eval (z ∘ σ.symm) := by
  funext i
  show Φ.base i + ∑ t, Φ.col i (σ t) * z t = Φ.base i + ∑ t, Φ.col i t * z (σ.symm t)
  rw [Fintype.sum_equiv σ (fun t => Φ.col i (σ t) * z t)
    (fun t => Φ.col i t * z (σ.symm t)) (fun t => by
      show Φ.col i (σ t) * z t = Φ.col i (σ t) * z (σ.symm (σ t))
      rw [Equiv.symm_apply_apply])]

end AffSite

/-- A mean over a progression, after a renaming of the variables. -/
lemma cavg_restrict (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (F : Pt N → ℂ) :
    cavg V.support F = cavg (restrict V σ).support (fun z => F (z ∘ σ.symm)) := by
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
  rw [himg,cavg,cavg,card_image_of_injective _ hinj,sum_image hinj.injOn]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  show F z = F ((z ∘ σ) ∘ σ.symm)
  congr 1
  funext t
  show z t = z (σ (σ.symm t))
  rw [Equiv.apply_symm_apply]

/-- An orbit after a renaming of the variables. -/
def permOrbit {d k : ℕ} (g : Orbit N d k) (σ : Fin (m + m') ≃ Fin N) :
    Orbit (m + m') d k where
  X z := g.X (z ∘ σ.symm)
  Z z := g.Z (z ∘ σ.symm)
  aff j := (g.aff j).substitute (fun i => Affine.coord (σ.symm i))
  quad j := (g.quad j).substitute (fun i => Affine.coord (σ.symm i))

/-- The path of an affine map along the kept part `W` of a progression, with
the frozen part fixed at `w₀`. -/
def keepPath (Φ : AffSite n (m + m')) (W : Progressions m) (w₀ : Pt m') :
    DI.Sample.Path n m :=
  (fun i j => (W.step:ℤ) * Φ.col i (Fin.castAdd m' j),Φ.eval (Fin.append W.base w₀))

lemma site_keepPath (Φ : AffSite n (m + m')) (W : Progressions m) (w₀ : Pt m')
    (y : Pt m) :
    site (keepPath Φ W w₀) y = Φ.eval (Fin.append (W.point y) w₀) := by
  funext i
  have e1 : Φ.eval (Fin.append (W.point y) w₀) i =
      Φ.base i + ∑ t : Fin (m + m'), Φ.col i t * (Fin.append (W.point y) w₀) t := rfl
  have e2 : Φ.eval (Fin.append W.base w₀) i =
      Φ.base i + ∑ t : Fin (m + m'), Φ.col i t * (Fin.append W.base w₀) t := rfl
  have e3 : site (keepPath Φ W w₀) y i =
      Φ.eval (Fin.append W.base w₀) i +
        ∑ j, y j * ((W.step:ℤ) * Φ.col i (Fin.castAdd m' j)) := rfl
  rw [e3,e1,e2,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Progressions.point]
  have e4 : ∑ j : Fin m, Φ.col i (Fin.castAdd m' j) *
        (W.base j + (W.step:ℤ) * y j) =
      ∑ j : Fin m, Φ.col i (Fin.castAdd m' j) * W.base j +
        ∑ j, y j * ((W.step:ℤ) * Φ.col i (Fin.castAdd m' j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e4]
  ring

/-- An orbit along the kept part `W` of a progression, with the frozen part
fixed at `w₀`. -/
def keepOrbit {d k : ℕ} (g : Orbit (m + m') d k) (W : Progressions m) (w₀ : Pt m') :
    Orbit m d k where
  X y := g.X (Fin.append (W.point y) w₀)
  Z y := g.Z (Fin.append (W.point y) w₀)
  aff j := (g.aff j).substitute (fun i => by
    cases i using Fin.addCases with
    | left t => simpa only [Fin.append_left] using W.affine t
    | right t => simpa only [Fin.append_right] using
        Affine.const (n:=m) (w₀ t : ℝ))
  quad j := (g.quad j).substitute (fun i => by
    cases i using Fin.addCases with
    | left t => simpa only [Fin.append_left] using W.affine t
    | right t => simpa only [Fin.append_right] using
        Affine.const (n:=m) (w₀ t : ℝ))

lemma modeValue_keepOrbit {d k : ℕ} (g : Orbit (m + m') d k) (W : Progressions m)
    (w₀ : Pt m') (u : Pt k) (T₁ : Vec d → ℂ) :
    DJ.modeValue (keepOrbit g W w₀) u T₁ =
      fun y => DJ.modeValue g u T₁ (Fin.append (W.point y) w₀) := by
  funext y
  unfold DJ.modeValue
  rfl

/-- A mean, over a progression in `m + m'` variables, of a term along an affine
map times a function is dominated by the probe average over the box of the
kept part, along the kept path, for one fixed value of the frozen part. -/
theorem keep_restrict (Φ : AffSite n (m + m')) (V : Progressions (m + m'))
    (H : DG.Term n) (χ : Pt (m + m') → ℂ) :
    ∃ w₀ ∈ (tail V).support,
      ‖cavg V.support (fun z => H.value (Φ.eval z) * χ z)‖ ≤
        ‖DG.probeAverage (head V).box H.value (keepPath Φ (head V) w₀)
          (fun y => χ (Fin.append ((head V).point y) w₀))‖ := by
  rw [cavg_split]
  obtain ⟨w₀,hw,hle⟩ := cavg_pick (tail V).support (tail V).present
    (fun y => cavg (head V).support
      (fun x => H.value (Φ.eval (Fin.append x y)) * χ (Fin.append x y)))
  refine ⟨w₀,hw,hle.trans (le_of_eq ?_)⟩
  rw [Progressions.average]
  unfold DG.probeAverage
  congr 1
  exact cavg.congr fun y _ => by rw [site_keepPath]

end DX
end FourTerm
