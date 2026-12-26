module

public import FourTermBound.DVForms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

variable {n m d k : ℕ} {I J : Box}

theorem Quadratic.pull {f : Pt I.n → ℝ} (h : Quadratic f) (j : Cut J I) :
    Quadratic (f ∘ j.atPt) := by
  obtain ⟨Q,hQ⟩ := h
  simp only [Function.comp_def,← hQ]
  exact Q.compose j

/-- On two lists, a polynomial of degree at most two is a sum of a polynomial on
each list and terms linear in the second list with affine coefficients in the first. -/
def Mixed (f : Pt n → Pt m → ℝ) : Prop :=
  ∃ (P : Pt n → ℝ) (Q : Pt m → ℝ) (A : Fin m → Pt n → ℝ),
    Quadratic P ∧ Quadratic Q ∧ (∀ i, Affine (A i)) ∧
    ∀ x u, f x u = P x + Q u + ∑ i, A i x * u i

namespace Mixed
variable {f g : Pt n → Pt m → ℝ}

lemma left {P : Pt n → ℝ} (h : Quadratic P) : Mixed (fun x (_ : Pt m) => P x) :=
  ⟨P,fun _ => 0,fun _ _ => 0,h,Quadratic.const _,fun _ => Affine.const _,by simp⟩

lemma right {Q : Pt m → ℝ} (h : Quadratic Q) : Mixed (fun (_ : Pt n) u => Q u) :=
  ⟨fun _ => 0,Q,fun _ _ => 0,Quadratic.const _,h,fun _ => Affine.const _,by simp⟩

lemma add (h : Mixed f) (h' : Mixed g) : Mixed (fun x u => f x u + g x u) := by
  obtain ⟨P,Q,A,hp,hq,ha,he⟩ := h
  obtain ⟨R,S,B,hr,hs,hb,hf⟩ := h'
  refine ⟨_,_,_,hp.add hr,hq.add hs,fun i => (ha i).add (hb i),?_⟩
  intro x u
  simp only [he,hf,add_mul,sum_add_distrib]
  ring

lemma scale (h : Mixed f) (c : ℝ) : Mixed (fun x u => c*f x u) := by
  obtain ⟨P,Q,A,hp,hq,ha,he⟩ := h
  refine ⟨_,_,_,hp.mul_left c,hq.mul_left c,fun i => (ha i).mul_left c,?_⟩
  intro x u
  simp only [he,mul_add,mul_sum,mul_assoc]

lemma sum {α : Type} (s : Finset α) (F : α → Pt n → Pt m → ℝ) (h : ∀ i, Mixed (F i)) :
    Mixed (fun x u => ∑ i ∈ s, F i x u) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (left (m:=m) (Quadratic.const (n:=n) 0))
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

lemma pull {f : Pt I.n → Pt m → ℝ} (h : Mixed f) (j : Cut J I) :
    Mixed (fun x u => f (j.atPt x) u) := by
  obtain ⟨P,Q,A,hp,hq,ha,he⟩ := h
  exact ⟨_,_,_,hp.pull j,hq,fun i => (ha i).pull j,fun x u => he _ u⟩

lemma cross {P : Pt n → ℝ} {Q : Pt m → ℝ} (h : Affine P) (g : Affine Q) :
    Mixed (fun x u => P x * Q u) := by
  obtain ⟨b,a,rfl⟩ := g
  refine ⟨_,_,_,h.quadratic.mul_left b,Quadratic.const 0,fun i => h.mul_left (a i),?_⟩
  intro x u
  simp only [form,mul_add,mul_sum,add_zero]
  rw [mul_comm (P x) b]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma pair {P R : Pt n → ℝ} {Q S : Pt m → ℝ}
    (hp : Affine P) (hr : Affine R) (hq : Affine Q) (hs : Affine S) :
    Mixed (fun x u => (P x + Q u)*(R x + S u)) := by
  have e : (fun x u => (P x + Q u)*(R x + S u)) =
      (fun x u => (P x*R x + Q u*S u) + (P x*S u + R x*Q u)) := by
    funext x u
    ring
  rw [e]
  exact ((left (hp.product hr)).add (right (hq.product hs))).add
    ((cross hp hs).add (cross hr hq))

lemma bilinear (G : Law d k) {P R : Pt n → Vec d} {Q S : Pt m → Vec d}
    (hp : ∀ i, Affine (fun x => P x i)) (hr : ∀ i, Affine (fun x => R x i))
    (hq : ∀ i, Affine (fun u => Q u i)) (hs : ∀ i, Affine (fun u => S u i)) (j : Fin k) :
    Mixed (fun x u => G.cross (P x+Q u) (R x+S u) j) := by
  simp only [Law.cross,Pi.add_apply,mul_assoc]
  exact Mixed.sum _ _ fun i => Mixed.sum _ _ fun l =>
    (pair (hp i) (hr l) (hq i) (hs l)).scale _

end Mixed

structure Joint (n m d k : ℕ) where
  X : Pt n → Vec d
  Y : Pt m → Vec d
  Z : Pt n → Pt m → Vec k
  horiz : ∀ i, Affine (fun x => X x i)
  horiz' : ∀ i, Affine (fun u => Y u i)
  central : ∀ j, Mixed (fun x u => Z x u j)

def Joint.atXY (G : Joint n m d k) (F : Test d k) (x : Pt n) (u : Pt m) (b : Vec k) :=
  F.F (G.X x+G.Y u) (G.Z x u+b)

end FourTerm
