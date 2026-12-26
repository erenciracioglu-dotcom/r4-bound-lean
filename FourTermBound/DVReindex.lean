module

public import FourTermBound.DVHessian
public import FourTermBound.DVModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {n m d k : ℕ} {f : Pt n → ℝ} {φ : Pt m → Pt n}

theorem Affine.sum {ι : Type} (s : Finset ι) (g : ι → Pt n → ℝ)
    (h : ∀ i, Affine (g i)) : Affine (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (n:=n) 0)
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma Affine.coord (i : Fin n) : Affine (fun x : Pt n => (x i:ℝ)) :=
  intCoord (AddMonoidHom.id _) i

lemma Affine.mul_right (hf : Affine f) (c : ℝ) : Affine (fun x => f x*c) := by
  simpa only [mul_comm c] using hf.mul_left c

lemma Affine.substitute (hf : Affine f) (h : ∀ i, Affine (fun x => (φ x i:ℝ))) :
    Affine (fun x => f (φ x)) := by
  obtain ⟨c,a,rfl⟩ := hf
  exact (const c).add (Affine.sum univ _ fun i => (h i).mul_left (a i))

lemma Quadratic.substitute (hf : Quadratic f) (h : ∀ i, Affine (fun x => (φ x i:ℝ))) :
    Quadratic (fun x => f (φ x)) := by
  obtain ⟨Q,hQ⟩ := hf
  simp only [← hQ,Quad.eval,mul_assoc]
  refine Quadratic.add (Quadratic.add (.const _) ?_) ?_
  · exact Quadratic.sum univ _ fun i => (h i).quadratic.mul_left _
  · exact Quadratic.sum univ _ fun i => Quadratic.sum univ _ fun j =>
      ((h i).product (h j)).mul_left _

lemma Quadratic.derivative (hf : Quadratic f) (s : Pt n) : Affine (fun t => f (t+s)-f t) := by
  obtain ⟨Q,hQ⟩ := hf
  have ha (t) : f (t+s) - f t =
      DK.bilinear Q t s + DK.bilinear Q s t + (f s-f 0) := by
    have he := DK.delta Q 0 t s
    simp only [zero_add,hQ] at he
    linarith only [he]
  simp_rw [ha]
  refine Affine.add (Affine.add ?_ ?_) (Affine.const _)
  · exact Affine.sum univ _ fun i => Affine.sum univ _ fun j =>
      ((Affine.coord i).mul_left (Q.q i j)).mul_right (s j)
  · exact Affine.sum univ _ fun i => Affine.sum univ _ fun j =>
      (Affine.coord j).mul_left _

namespace Progressions
variable (U : Progressions n)

abbrev box : Box := ⟨n,U.len,U.nonempty⟩
def point (x : Pt n) : Pt n := fun i => U.base i + U.step * x i

lemma affine (i : Fin n) : Affine fun x => (U.point x i:ℝ) := by
  simp only [point,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  exact (Affine.const _).add ((Affine.coord i).mul_left _)

def reindex (g : Orbit n d k) : Orbit n d k where
  X x := g.X (U.point x)
  Z x := g.Z (U.point x)
  aff i := (g.aff i).substitute U.affine
  quad i := (g.quad i).substitute U.affine

lemma inj_point : Function.Injective U.point := by
  have hp : (U.step:ℤ) ≠ 0 := by exact_mod_cast U.positive.ne'
  intro x y e
  funext i
  exact mul_left_cancel₀ hp (add_left_cancel (congrFun e i))

lemma image_point : U.box.sites.image U.point = U.support := by
  ext y
  rw [mem_image,U.mem_support]
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    exact mem_image.mpr ⟨x i,Fintype.mem_piFinset.mp hx i,rfl⟩
  · intro hy
    choose x hx he using fun i => mem_image.mp (hy i)
    exact ⟨x,Fintype.mem_piFinset.mpr hx,funext he⟩

lemma average (f : Pt n → ℂ) : cavg U.support f = cavg U.box.sites (fun t => f (U.point t)) := by
  rw [← U.image_point,cavg,cavg,card_image_of_injective _ U.inj_point,sum_image U.inj_point.injOn]

end Progressions
end FourTerm
