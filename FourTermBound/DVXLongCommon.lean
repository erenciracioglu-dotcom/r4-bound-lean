module

public import FourTermBound.DVXLongPath
public import FourTermBound.DVXRescale

@[expose] public section

/-!
# The long path and the long orbit of a piece against those of the progression

Written by Claude (step C4 for `SampleContacts`). For two progressions in the
long variables whose steps differ by a factor `q`, whatever their base points
and whatever the fixed actual parts: the slopes of the long path of the first
are those of the second read at the multiples of `q`, and so is the principal
part of the long orbit. These are the two hypotheses of `factor_rescale`.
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
open DN DN.Groups DI.Sample DH

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}
variable {A : Chart p w U}

/-- The increment of an affine function does not depend on the base point. -/
lemma aff_base {N : ℕ} {f : Pt N → ℝ} (hf : Affine f) (p₀ p₁ δ : Pt N) :
    f (p₀ + δ) - f p₀ = f (p₁ + δ) - f p₁ := by
  obtain ⟨b,a,rfl⟩ := hf
  simp only [form,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
  ring

/-- The second difference of a quadratic function does not depend on the base
point. -/
lemma high_base {N : ℕ} {f : Pt N → ℝ} (hf : Quadratic f) (p₀ p₁ δ : Pt N) :
    (f (p₀ + δ) + f (p₀ - δ))/2 - f p₀ = (f (p₁ + δ) + f (p₁ - δ))/2 - f p₁ := by
  obtain ⟨Q,hQ⟩ := hf
  have h0 := DK.delta Q (p₀ - δ) δ δ
  have h1 := DK.delta Q (p₁ - δ) δ δ
  rw [sub_add_cancel,hQ,hQ,hQ] at h0 h1
  linarith only [h0,h1]

/-- The displacement in the parameter variables of a step `s * y` in the long
variables. -/
def longShift (s : ℤ) (y : Pt A.longs) : Pt (A.longs + A.actual) :=
  Fin.append (fun t => s * y t) (0 : Pt A.actual)

lemma append_point (W : Progressions A.longs) (w₀ : Pt A.actual) (y : Pt A.longs) :
    Fin.append (W.point y) w₀ = Fin.append W.base w₀ + longShift (W.step:ℤ) y := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    rw [Pi.add_apply,Fin.append_left,Fin.append_left]
    show W.base t + (W.step:ℤ) * y t = W.base t + Fin.append (fun t => (W.step:ℤ) * y t)
      (0 : Pt A.actual) (Fin.castAdd A.actual t)
    rw [Fin.append_left]
  | right t =>
    rw [Pi.add_apply,Fin.append_right,Fin.append_right]
    show w₀ t = w₀ t + Fin.append (fun t => (W.step:ℤ) * y t)
      (0 : Pt A.actual) (Fin.natAdd A.longs t)
    rw [Fin.append_right,Pi.zero_apply,add_zero]

lemma longShift_neg (s : ℤ) (y : Pt A.longs) :
    longShift (A:=A) s (-y) = -longShift s y := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * (-y) t) (0 : Pt A.actual) (Fin.castAdd A.actual t) =
      -Fin.append (fun t => s * y t) (0 : Pt A.actual) (Fin.castAdd A.actual t)
    rw [Fin.append_left,Fin.append_left,Pi.neg_apply,mul_neg]
  | right t =>
    show Fin.append (fun t => s * (-y) t) (0 : Pt A.actual) (Fin.natAdd A.longs t) =
      -Fin.append (fun t => s * y t) (0 : Pt A.actual) (Fin.natAdd A.longs t)
    rw [Fin.append_right,Fin.append_right,Pi.zero_apply,neg_zero]

lemma longShift_zero (s : ℤ) : longShift (A:=A) s 0 = 0 := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * (0 : Pt A.longs) t) (0 : Pt A.actual)
      (Fin.castAdd A.actual t) = 0
    rw [Fin.append_left,Pi.zero_apply,mul_zero]
  | right t =>
    show Fin.append (fun t => s * (0 : Pt A.longs) t) (0 : Pt A.actual)
      (Fin.natAdd A.longs t) = 0
    rw [Fin.append_right,Pi.zero_apply]

lemma longShift_mul (s : ℤ) (q : ℕ) (y : Pt A.longs) :
    longShift (A:=A) (s * q) y = longShift s ((q:ℤ) • y) := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    show Fin.append (fun t => s * q * y t) (0 : Pt A.actual) (Fin.castAdd A.actual t) =
      Fin.append (fun t => s * ((q:ℤ) • y) t) (0 : Pt A.actual) (Fin.castAdd A.actual t)
    rw [Fin.append_left,Fin.append_left,Pi.smul_apply,smul_eq_mul,mul_assoc]
  | right t =>
    show Fin.append (fun t => s * q * y t) (0 : Pt A.actual) (Fin.natAdd A.longs t) =
      Fin.append (fun t => s * ((q:ℤ) • y) t) (0 : Pt A.actual) (Fin.natAdd A.longs t)
    rw [Fin.append_right,Fin.append_right]

/-- The slopes of the long path of a progression whose step is `q` times that
of another are the slopes of the other read at the multiples of `q`. -/
lemma longPath_motion (R : Spatial A) (W' W : Progressions A.longs) (w' w₀ : Pt A.actual)
    (q : ℕ) (hq : W'.step = W.step * q) (y : Pt A.longs) :
    motion (longPath R W' w').1 y = motion (longPath R W w₀).1 ((q:ℤ) • y) := by
  funext i
  show ∑ j, y j * ((W'.step:ℤ) * R.col i (Fin.castAdd A.actual j)) =
    ∑ j, ((q:ℤ) • y) j * ((W.step:ℤ) * R.col i (Fin.castAdd A.actual j))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hq,Nat.cast_mul,Pi.smul_apply,smul_eq_mul]
  ring

/-- The principal part of the long orbit of a progression whose step is `q`
times that of another is that of the other read at the multiples of `q`. -/
lemma longOrbit_principal {d' k' : ℕ} (g : Orbit (A.longs + A.actual) d' k')
    (W' W : Progressions A.longs) (w' w₀ : Pt A.actual) (q : ℕ)
    (hq : W'.step = W.step * q) (y : Pt A.longs) :
    principal (longOrbit g W' w') y = principal (longOrbit g W w₀) ((q:ℤ) • y) := by
  have hδ : longShift (A:=A) (W'.step:ℤ) y = longShift (W.step:ℤ) ((q:ℤ) • y) := by
    rw [hq,Nat.cast_mul,longShift_mul]
  have e1 : Fin.append (W'.point y) w' =
      Fin.append W'.base w' + longShift (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point W' w' y,hδ]
  have e2 : Fin.append (W'.point (-y)) w' =
      Fin.append W'.base w' - longShift (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point W' w' (-y),longShift_neg,hδ,sub_eq_add_neg]
  have e3 : Fin.append (W'.point 0) w' = Fin.append W'.base w' := by
    rw [append_point W' w' 0,longShift_zero,add_zero]
  have e4 : Fin.append (W.point ((q:ℤ) • y)) w₀ =
      Fin.append W.base w₀ + longShift (W.step:ℤ) ((q:ℤ) • y) :=
    append_point W w₀ ((q:ℤ) • y)
  have e5 : Fin.append (W.point (-((q:ℤ) • y))) w₀ =
      Fin.append W.base w₀ - longShift (W.step:ℤ) ((q:ℤ) • y) := by
    rw [append_point W w₀ (-((q:ℤ) • y)),longShift_neg,sub_eq_add_neg]
  have e6 : Fin.append (W.point 0) w₀ = Fin.append W.base w₀ := by
    rw [append_point W w₀ 0,longShift_zero,add_zero]
  refine Prod.ext ?_ ?_
  · funext j
    show g.X (Fin.append (W'.point y) w') j - g.X (Fin.append (W'.point 0) w') j =
      g.X (Fin.append (W.point ((q:ℤ) • y)) w₀) j - g.X (Fin.append (W.point 0) w₀) j
    rw [e1,e3,e4,e6]
    exact aff_base (g.aff j) _ _ _
  · funext j
    show (g.Z (Fin.append (W'.point y) w') j + g.Z (Fin.append (W'.point (-y)) w') j)/2 -
        g.Z (Fin.append (W'.point 0) w') j =
      (g.Z (Fin.append (W.point ((q:ℤ) • y)) w₀) j +
        g.Z (Fin.append (W.point (-((q:ℤ) • y))) w₀) j)/2 -
        g.Z (Fin.append (W.point 0) w₀) j
    rw [e1,e2,e3,e4,e5,e6]
    exact high_base (g.quad j) _ _ _

end DX
end FourTerm
