module

public import FourTermBound.DVDSFactor

@[expose] public section

/-!
# Astra's factors under a renumbering and a rescaling of the variables

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). The left factor of the raw form of statement 4 is one of Astra's
factors (`DS.Factor`: real polynomials, of degree one in the horizontal part
and of degree two in the central part) in the normalized long coordinates
and the labels, in Astra's order. The left piece of the reassembled product
is first obtained as a factor in the coordinates of the sample, in the order
of the chart. `reindexFactor` passes from one to the other: old variable `i`
is `lam i` times new variable `τ i`, for a numbering `τ` and real scales
`lam` (`reindexFactor_eval`).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

variable {m a d k : ℕ}

/-- A form in new variables: old variable `i` is `lam i` times new variable
`τ i`. -/
def reindexForm (f : CX.Form m) (τ : Fin m ≃ Fin a) (lam : Vec m) : CX.Form a where
  c := f.c
  l := fun u => lam (τ.symm u) * f.l (τ.symm u)
  H := fun u v => lam (τ.symm u) * lam (τ.symm v) * f.H (τ.symm u) (τ.symm v)
  symm := fun u v => by
    rw [f.symm (τ.symm u) (τ.symm v)]
    ring

lemma reindexForm_eval (f : CX.Form m) (τ : Fin m ≃ Fin a) (lam : Vec m) (X : Vec a) :
    (reindexForm f τ lam).eval X = f.eval (fun i => lam i * X (τ i)) := by
  have key : ∀ i : Fin m,
      lam (τ.symm (τ i)) * f.l (τ.symm (τ i)) * X (τ i) +
        (∑ v, lam (τ.symm (τ i)) * lam (τ.symm v) * f.H (τ.symm (τ i)) (τ.symm v) * X v) *
          X (τ i) / 2 =
      f.l i * (lam i * X (τ i)) +
        (∑ j, f.H i j * (lam j * X (τ j))) * (lam i * X (τ i)) / 2 := by
    intro i
    rw [Equiv.symm_apply_apply]
    have e : ∑ v, lam i * lam (τ.symm v) * f.H i (τ.symm v) * X v =
        ∑ j, lam i * lam j * f.H i j * X (τ j) := by
      rw [← Equiv.sum_comp τ (fun v => lam i * lam (τ.symm v) * f.H i (τ.symm v) * X v)]
      simp only [Equiv.symm_apply_apply]
    have e' : ∑ j, lam i * lam j * f.H i j * X (τ j) =
        lam i * ∑ j, f.H i j * (lam j * X (τ j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e,e']
    ring
  have h1 : ∑ u, (lam (τ.symm u) * f.l (τ.symm u) * X u +
        (∑ v, lam (τ.symm u) * lam (τ.symm v) * f.H (τ.symm u) (τ.symm v) * X v) *
          X u / 2) =
      ∑ i, (lam (τ.symm (τ i)) * f.l (τ.symm (τ i)) * X (τ i) +
        (∑ v, lam (τ.symm (τ i)) * lam (τ.symm v) * f.H (τ.symm (τ i)) (τ.symm v) * X v) *
          X (τ i) / 2) :=
    (Equiv.sum_comp τ (fun u => lam (τ.symm u) * f.l (τ.symm u) * X u +
      (∑ v, lam (τ.symm u) * lam (τ.symm v) * f.H (τ.symm u) (τ.symm v) * X v) *
        X u / 2)).symm
  show f.c + ∑ u, (lam (τ.symm u) * f.l (τ.symm u) * X u +
        (∑ v, lam (τ.symm u) * lam (τ.symm v) * f.H (τ.symm u) (τ.symm v) * X v) *
          X u / 2) =
    f.c + ∑ i, (f.l i * (lam i * X (τ i)) +
      (∑ j, f.H i j * (lam j * X (τ j))) * (lam i * X (τ i)) / 2)
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun i _ => key i

/-- A factor in new variables: old variable `i` is `lam i` times new
variable `τ i`. -/
def reindexFactor (Q : DS.Factor m d k) (τ : Fin m ≃ Fin a) (lam : Vec m) :
    DS.Factor a d k where
  X j := reindexForm (Q.X j) τ lam
  Z j := reindexForm (Q.Z j) τ lam
  affine j := by
    funext u v
    show lam (τ.symm u) * lam (τ.symm v) * (Q.X j).H (τ.symm u) (τ.symm v) = 0
    rw [Q.affine j]
    simp only [Pi.zero_apply,mul_zero]

lemma reindexFactor_eval (Q : DS.Factor m d k) (τ : Fin m ≃ Fin a) (lam : Vec m)
    (X : Vec a) :
    (reindexFactor Q τ lam).eval X = Q.eval (fun i => lam i * X (τ i)) :=
  Prod.ext (funext fun j => reindexForm_eval (Q.X j) τ lam X)
    (funext fun j => reindexForm_eval (Q.Z j) τ lam X)

end DX
end FourTerm
