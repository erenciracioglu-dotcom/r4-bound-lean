module

public import FourTermBound.DVXStackInsert
public import FourTermBound.DVFormExtension

@[expose] public section

/-!
# The stacked inserted map along affine variables is an orbit

Written by Claude (step C7 for `SampleContacts`, first tool for parts a4 and
a5 of the plan in the work log). In Astra's template for the simpler
sampling rule the inserted map is one fixed linear map, and an inserted
factor along an affine variable is an orbit by `DH.embed`. On a block the
inserted map depends on the frozen variables (`stackInsertion z`). When the
frozen variables are themselves affine functions of the variables of the
orbit, the inserted factor is still an orbit: its horizontal part does not
depend on the frozen variables, and its central part is a sum of products
of two affine functions. `stackOrbit` is that orbit; `stackOrbit_at` says
that its points are the inserted factors.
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

variable {n m' d k : ℕ}

lemma stackInt_affine {zf : Pt n → Pt m'}
    (hz : ∀ t, FourTerm.Affine (fun x => ((zf x t : ℤ) : ℝ))) (t : Fin (m' + 1)) :
    FourTerm.Affine (fun x => ((stackInt (zf x) t : ℤ) : ℝ)) := by
  cases t using Fin.cases with
  | zero => simpa [stackInt] using FourTerm.Affine.const (n:=n) 1
  | succ s => simpa [stackInt] using hz s

/-- The horizontal part of the stacked inserted map does not depend on the
frozen variables. -/
lemma expand_stack_fst (q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d) (z : Pt m')
    (u : Vec (d + k * (m' + 1))) :
    (DH.expand k q K₀ (evStack z u)).1 =
      (DH.expand k q K₀ (evStack (0 : Pt m') u)).1 := by
  show K₀ ((q:ℝ) • fun j => evStack z u (Fin.castAdd k j)) =
    K₀ ((q:ℝ) • fun j => evStack (0 : Pt m') u (Fin.castAdd k j))
  simp only [evStack_left]

lemma expand_stack_snd (q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d) (z : Pt m')
    (u : Vec (d + k * (m' + 1))) (i : Fin k) :
    (DH.expand k q K₀ (evStack z u)).2 i =
      ∑ t, (stackInt z t : ℝ) * u (Fin.natAdd d (finProdFinEquiv (i,t))) :=
  evStack_right z u i

/-- The stacked inserted factor along an affine variable `f`, with frozen
variables `zf` that are affine in the variables of the orbit. -/
def stackOrbit (q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d) (zf : Pt n → Pt m')
    (hz : ∀ t, FourTerm.Affine (fun x => ((zf x t : ℤ) : ℝ)))
    {f : Pt n → Vec (d + k * (m' + 1))} (hf : Phase.Coordinates f) : Orbit n d k where
  X x := (DH.expand k q K₀ (evStack (zf x) (f x))).1
  Z x := (DH.expand k q K₀ (evStack (zf x) (f x))).2
  aff j := by
    have h := (DH.embed ((DH.expand k q K₀).comp (evStack (0 : Pt m'))) hf).aff j
    have e : (fun x => (DH.expand k q K₀ (evStack (zf x) (f x))).1 j) =
        fun x => (DH.embed ((DH.expand k q K₀).comp (evStack (0 : Pt m'))) hf).X x j := by
      funext x
      rw [expand_stack_fst]
      rfl
    show FourTerm.Affine (fun x => (DH.expand k q K₀ (evStack (zf x) (f x))).1 j)
    rw [e]
    exact h
  quad i := by
    have e : (fun x => (DH.expand k q K₀ (evStack (zf x) (f x))).2 i) =
        fun x => ∑ t ∈ Finset.univ, ((stackInt (zf x) t : ℤ) : ℝ) *
          f x (Fin.natAdd d (finProdFinEquiv (i,t))) := by
      funext x
      exact expand_stack_snd q K₀ (zf x) (f x) i
    show Quadratic (fun x => (DH.expand k q K₀ (evStack (zf x) (f x))).2 i)
    rw [e]
    exact Quadratic.sum Finset.univ _ fun t => (stackInt_affine hz t).product (hf _)

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

/-- The points of the stacked orbit are the stacked inserted factors. -/
lemma stackOrbit_at (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (zf : Pt n → Pt m')
    (hz : ∀ t, FourTerm.Affine (fun x => ((zf x t : ℤ) : ℝ)))
    {f : Pt n → Vec (d + k * (m' + 1))} (hf : Phase.Coordinates f) (x : Pt n) :
    DH.pointAt (stackOrbit q K₀ zf hz hf) x = (stackInsertion (zf x) q hi).J (f x) := rfl

end DX
end FourTerm
