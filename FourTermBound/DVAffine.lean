module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {I L M : Box} {n m : ℕ}

def Cut.comp (v : Cut L M) (u : Cut I L) : Cut I M where
  base := v.base + v.lin u.base
  lin := v.lin.comp u.lin
  into x hx := by
    simpa only [AddMonoidHom.comp_apply, add_assoc, map_add] using
      v.into _ (u.into x hx)
  inj := by
    intro x hx y hy e
    apply u.inj hx hy
    apply v.inj (u.into _ hx) (u.into _ hy)
    simpa only [AddMonoidHom.comp_apply, add_assoc, map_add] using e

@[simp] theorem Cut.comp_at (v : Cut L M) (u : Cut I L) (x : Pt I.n) :
    (v.comp u).atPt x = v.atPt (u.atPt x) := by
  simp only [comp, atPt, AddMonoidHom.comp_apply, map_add, add_assoc]

def axis (i : Fin n) : Pt n := Pi.single i 1

theorem split_point (x : Pt n) : x = ∑ j, (x j) • axis j := by
  ext i
  simp [axis, Pi.single_apply]

def form (b : ℝ) (a : Fin n → ℝ) (x : Pt n) : ℝ :=
  b + ∑ j, a j * x j

theorem Cut.form_at (u : Cut I L) (i : Fin L.n) (x : Pt I.n) :
    (u.atPt x i : ℝ) = form (u.base i) (fun j => (u.lin (axis j) i : ℝ)) x := by
  have he := congrArg u.lin (split_point x)
  rw [map_sum] at he
  simp only [map_zsmul] at he
  have hei := congrFun he i
  simp only [Finset.sum_apply, Pi.smul_apply] at hei
  simp only [atPt, hei, Pi.add_apply, zsmul_eq_mul, Int.cast_id, Int.cast_add, Int.cast_sum, Int.cast_mul, form, mul_comm]

def Quadratic (f : Pt n → ℝ) : Prop := ∃ Q : Quad n, ∀ x, Q.eval x = f x

theorem Quadratic.const (c : ℝ) : Quadratic (n := n) (fun _ => c) :=
  ⟨⟨c, 0, 0⟩, fun x => by simp [Quad.eval]⟩

theorem Quadratic.add {f g : Pt n → ℝ} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun x => f x + g x) := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨G, hg⟩ := hg
  refine ⟨⟨F.c + G.c, F.l + G.l, F.q + G.q⟩, fun x => ?_⟩
  dsimp only
  rw [← hf, ← hg]
  simp only [Quad.eval, Pi.add_apply, add_mul, sum_add_distrib]
  ring

theorem Quadratic.mul_left {f : Pt n → ℝ} (hf : Quadratic f) (c : ℝ) :
    Quadratic (fun x => c * f x) := by
  obtain ⟨F, hf⟩ := hf
  refine ⟨⟨c * F.c, fun i => c * F.l i, fun i j => c * F.q i j⟩, fun x => ?_⟩
  dsimp only
  rw [← hf]
  simp only [Quad.eval, mul_add, mul_sum, mul_assoc]

theorem Quadratic.sum {ι : Type} (s : Finset ι) (f : ι → Pt n → ℝ)
    (h : ∀ i, Quadratic (f i)) : Quadratic (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (n := n) 0)
  | @insert a s ha ih =>
    simpa only [sum_insert ha] using (h a).add ih

theorem quadratic_form (b : ℝ) (a : Fin n → ℝ) : Quadratic (form b a) :=
  ⟨⟨b, a, 0⟩, fun x => by simp [Quad.eval, form]⟩

theorem forms_product (b b' : ℝ) (a a' : Fin n → ℝ) :
    Quadratic (fun x => form b a x * form b' a' x) := by
  refine ⟨⟨b*b', fun i => b*a' i + b'*a i, fun i j => a i * a' j⟩, fun x => ?_⟩
  simp only [Quad.eval, form, add_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  ring_nf
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Cut.coordinate (u : Cut I L) (i : Fin L.n) :
    Quadratic fun x => (u.atPt x i : ℝ) := by
  simp only [u.form_at]
  apply quadratic_form

theorem Cut.pair (u : Cut I L) (i j : Fin L.n) :
    Quadratic fun x => (u.atPt x i : ℝ) * u.atPt x j := by
  simp only [u.form_at]
  apply forms_product

theorem Quad.compose (Q : Quad L.n) (u : Cut I L) :
    Quadratic fun x => Q.eval (u.atPt x) := by
  simp only [eval, mul_assoc]
  refine Quadratic.add (Quadratic.add (.const _) ?_) ?_
  · exact Quadratic.sum univ _ fun i => (u.coordinate i).mul_left _
  · exact Quadratic.sum univ _ fun i => Quadratic.sum univ _ fun j => (u.pair i j).mul_left _

def Quad.pull (Q : Quad L.n) (u : Cut I L) : Quad I.n :=
  (Q.compose u).choose

@[simp] theorem Quad.pull_eval (Q : Quad L.n) (u : Cut I L) (x : Pt I.n) :
    (Q.pull u).eval x = Q.eval (u.atPt x) := (Q.compose u).choose_spec x

end FourTerm
