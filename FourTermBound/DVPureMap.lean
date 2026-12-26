module

public import FourTermBound.DVPrincipalPart
public import FourTermBound.DVRealCoefficients

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

abbrev Line (n d : ℕ) := Pt n →+ Vec d

structure Pure (f : Pt n → Vec d) : Prop where
  quad : ∀ j, Quadratic (fun x => f x j)
  zero : f 0 = 0
  even : ∀ x, f (-x) = f x

variable {f f' : Pt n → Vec d}

lemma line_affine (u : Line n d) : Phase.Coordinates u := by
  intro j
  refine ⟨0,fun i => u (axis i) j,funext fun x => ?_⟩
  have h := congrArg u (split_point x)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  rw [h]
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,form,zero_add,mul_comm]

lemma Pure.high (h : Pure f) (x : Pt n) (i : Fin d) :
    DH.high (fun y => f y i) x = f x i := by
  simp only [DH.high,h.even,h.zero,Pi.zero_apply]
  ring

lemma quad_diff {u v : Pt n → ℝ} (hu : Quadratic u) (hv : Quadratic v) :
    Quadratic (fun x => u x-v x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hu.add (hv.mul_left (-1))

lemma Pure.of_principal (g : Orbit n k d) : Pure fun x => (principal g x).2 := by
  constructor
  · intro i
    simpa only [principal,sub_sub_cancel] using quad_diff (g.quad i)
      (high.remainder (g.quad i)).quadratic
  · ext i
    simp only [principal,DH.high,neg_zero,Pi.zero_apply]
    ring
  intro y
  ext i
  simp only [principal,DH.high,neg_neg]
  ring

lemma Pure.add (h : Pure f) (h' : Pure f') : Pure (fun x => f x + f' x) :=
  ⟨fun j => (h.quad j).add (h'.quad j),by rw [h.zero,h'.zero,zero_add],
    fun x => by rw [h.even,h'.even]⟩

lemma Pure.sub (h : Pure f) (h' : Pure f') : Pure (fun x => f x - f' x) :=
  ⟨fun j => quad_diff (h.quad j) (h'.quad j),by rw [h.zero,h'.zero,sub_self],
    fun x => by rw [h.even,h'.even]⟩

lemma Pure.through (h : Pure f) (T : Vec d →ₗ[ℝ] Vec k) : Pure (fun y => T (f y)) := by
  refine ⟨fun j => ?_,by rw [h.zero,map_zero],fun _ => by rw [h.even]⟩
  rw [show (fun y => T (f y) j) = fun y => ∑ i, f y i * T (Pi.single i 1) j from
    funext fun _ => Phase.apply_linear T _ j]
  refine Quadratic.sum univ _ fun i => ?_
  simpa only [mul_comm] using (h.quad i).mul_left (T (Pi.single i 1) j)

end DH
end FourTerm
