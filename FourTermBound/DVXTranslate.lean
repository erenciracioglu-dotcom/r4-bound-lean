module

public import FourTermBound.DVGroup
public import FourTermBound.DVAffine

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
variable {n d k : ℕ}

lemma form_shift (b : ℝ) (a : Fin n → ℝ) (x u : Pt n) :
    form b a (x + u) = form (form b a u) a x := by
  simp only [form,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
  ring

lemma affine_shift {f : Pt n → ℝ} (h : Affine f) (u : Pt n) :
    Affine fun x => f (x + u) := by
  obtain ⟨b,a,rfl⟩ := h
  exact ⟨form b a u,a,funext fun x => form_shift b a x u⟩

lemma coordinate_shift (u : Pt n) (i : Fin n) (x : Pt n) :
    (((x + u) i : ℤ) : ℝ) = form (u i) (fun j => if j = i then 1 else 0) x := by
  simp only [form,Pi.add_apply,Int.cast_add,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true]
  ring

lemma quadratic_shift {f : Pt n → ℝ} (h : Quadratic f) (u : Pt n) :
    Quadratic fun x => f (x + u) := by
  obtain ⟨Q,hQ⟩ := h
  have he (x : Pt n) : f (x + u) = Q.c + (∑ i, Q.l i * form (u i) (fun j => if j = i then 1 else 0) x) +
      ∑ i, ∑ j, Q.q i j * (form (u i) (fun l => if l = i then 1 else 0) x *
        form (u j) (fun l => if l = j then 1 else 0) x) := by
    rw [← hQ]
    simp only [Quad.eval,mul_assoc,coordinate_shift]
  simp only [he]
  refine Quadratic.add (Quadratic.add (.const _) ?_) ?_
  · exact Quadratic.sum univ _ fun i => (quadratic_form _ _).mul_left _
  · exact Quadratic.sum univ _ fun i => Quadratic.sum univ _ fun j =>
      (forms_product _ _ _ _).mul_left _

/-- The same test read after an integer translation of the point. -/
def shiftOrbit (g : Orbit n d k) (u : Pt n) : Orbit n d k where
  X x := g.X (x + u)
  Z x := g.Z (x + u)
  aff j := affine_shift (g.aff j) u
  quad j := quadratic_shift (g.quad j) u

lemma shiftOrbit_test (g : Orbit n d k) (u : Pt n) (F : Test d k) (x : Pt n) :
    (shiftOrbit g u).test F x = g.test F (x + u) := rfl

end DX
end FourTerm
