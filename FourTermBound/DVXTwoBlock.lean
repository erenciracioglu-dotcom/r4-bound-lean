module

public import FourTermBound.DVXKeepPath
public import FourTermBound.DVHighPart
public import FourTermBound.DVAffineRecovery

@[expose] public section

/-!
# A quadratic function of kept and frozen variables: its part of degree one in the kept ones

Written by Claude (step C5 for `SampleContacts`; DS section 3: the central
terms that are "at most linear in v ... have coefficients affine in z for
each v slope"). For a quadratic function `Q` of `m` kept variables `v` and
`m'` frozen variables `z`, the part of `Q (v, z)` that remains after its
degree-two part in `v` is removed is a constant in `v` plus `oddPart Q v z`,
and `oddPart` is linear in `v` with slopes that are affine in `z`. So it is
determined by the stacked slopes `oddPart Q (axis j) 0` and
`oddPart Q (axis j) (axis i) - oddPart Q (axis j) 0`. The same is stated
for the slices of an orbit in the two blocks of variables.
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

variable {n m m' d k : ℕ}

/-- An affine function is determined by its values at the origin and on the
axes. -/
lemma affine_expand {g : Pt n → ℝ} (h : Affine g) (z : Pt n) :
    g z = g 0 + ∑ i, (z i : ℝ) * (g (axis i) - g 0) := by
  obtain ⟨b,a,rfl⟩ := h
  have h0 : form b a (0 : Pt n) = b := by simp [form]
  have h1 (i : Fin n) : form b a (axis i) = b + a i := by
    simp [form,axis,Pi.single_apply]
  rw [h0]
  simp only [h1,add_sub_cancel_left]
  simp only [form]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Half the difference of a function at the points `(v, z)` and `(-v, z)`. -/
def oddPart (Q : Pt (m + m') → ℝ) (v : Pt m) (z : Pt m') : ℝ :=
  (Q (Fin.append v z) - Q (Fin.append (-v) z))/2

lemma oddPart_zero (Q : Pt (m + m') → ℝ) (z : Pt m') : oddPart Q 0 z = 0 := by
  unfold oddPart
  rw [neg_zero,sub_self,zero_div]

lemma oddPart_sub (Q₁ Q₂ : Pt (m + m') → ℝ) (v : Pt m) (z : Pt m') :
    oddPart (fun x => Q₁ x - Q₂ x) v z = oddPart Q₁ v z - oddPart Q₂ v z := by
  simp only [oddPart]
  ring

/-- The function of the kept variables, minus its degree-two part, is the
odd part plus the value at zero. -/
lemma lower_odd (Q : Pt (m + m') → ℝ) (v : Pt m) (z : Pt m') :
    Q (Fin.append v z) - DH.high (fun y => Q (Fin.append y z)) v =
      oddPart Q v z + Q (Fin.append 0 z) := by
  simp only [DH.high,oddPart]
  ring

lemma kept_affine (z : Pt m') (i : Fin (m + m')) :
    Affine (fun y : Pt m => ((Fin.append y z i : ℤ) : ℝ)) := by
  cases i using Fin.addCases with
  | left t => simpa only [Fin.append_left] using Affine.coord t
  | right t => simpa only [Fin.append_right] using Affine.const (n:=m) (z t : ℝ)

lemma frozen_affine (v : Pt m) (i : Fin (m + m')) :
    Affine (fun z : Pt m' => ((Fin.append v z i : ℤ) : ℝ)) := by
  cases i using Fin.addCases with
  | left t => simpa only [Fin.append_left] using Affine.const (n:=m') (v t : ℝ)
  | right t => simpa only [Fin.append_right] using Affine.coord t

/-- The odd part is linear in the kept variables. -/
lemma oddPart_linear {Q : Pt (m + m') → ℝ} (hQ : Quadratic Q) (v : Pt m) (z : Pt m') :
    oddPart Q v z = ∑ j, (v j : ℝ) * oddPart Q (axis j) z := by
  have hq : Quadratic (fun y : Pt m => Q (Fin.append y z)) :=
    hQ.substitute (kept_affine z)
  have h := affine_expand (DH.high.remainder hq) v
  simp only [lower_odd] at h
  rw [oddPart_zero] at h
  simp only [zero_add,add_sub_cancel_right] at h
  linarith only [h]

/-- The odd part is affine in the frozen variables. -/
lemma oddPart_affine {Q : Pt (m + m') → ℝ} (hQ : Quadratic Q) (v : Pt m) :
    Affine (fun z : Pt m' => oddPart Q v z) := by
  have hd := hQ.derivative (Fin.append (fun j => 2 * v j) (0 : Pt m'))
  have hs := hd.substitute (φ := fun z : Pt m' => Fin.append (-v) z) (frozen_affine (-v))
  have e : (fun z : Pt m' => oddPart Q v z) = fun z =>
      (Q (Fin.append (-v) z + Fin.append (fun j => 2 * v j) (0 : Pt m')) -
        Q (Fin.append (-v) z)) * (1/2) := by
    funext z
    have hp : Fin.append (-v) z + Fin.append (fun j => 2 * v j) (0 : Pt m') =
        Fin.append v z := by
      funext i
      cases i using Fin.addCases with
      | left t =>
        simp only [Pi.add_apply,Fin.append_left,Pi.neg_apply]
        ring
      | right t =>
        simp only [Pi.add_apply,Fin.append_right,Pi.zero_apply,add_zero]
    rw [hp]
    unfold oddPart
    ring
  rw [e]
  exact hs.mul_right (1/2)

/-- The odd part in stacked form: linear in the kept variables, with slopes
that are affine in the frozen variables. -/
theorem oddPart_stack {Q : Pt (m + m') → ℝ} (hQ : Quadratic Q) (v : Pt m) (z : Pt m') :
    oddPart Q v z = ∑ j, (v j : ℝ) * (oddPart Q (axis j) 0 +
      ∑ i, (z i : ℝ) * (oddPart Q (axis j) (axis i) - oddPart Q (axis j) 0)) := by
  rw [oddPart_linear hQ v z]
  exact sum_congr rfl fun j _ =>
    congrArg _ (affine_expand (oddPart_affine hQ (axis j)) z)

/-- The orbit in the kept variables at a fixed value of the frozen ones. -/
def slice (g : Orbit (m + m') d k) (z : Pt m') : Orbit m d k where
  X y := g.X (Fin.append y z)
  Z y := g.Z (Fin.append y z)
  aff j := (g.aff j).substitute (kept_affine z)
  quad j := (g.quad j).substitute (kept_affine z)

/-- The part of a slice below its degree-two part, in terms of the odd
part. -/
lemma lower_slice (g : Orbit (m + m') d k) (z : Pt m') (v : Pt m) (i : Fin k) :
    DH.lower (slice g z) v i =
      oddPart (fun x => g.Z x i) v z + g.Z (Fin.append 0 z) i :=
  lower_odd (fun x => g.Z x i) v z

end DX
end FourTerm
