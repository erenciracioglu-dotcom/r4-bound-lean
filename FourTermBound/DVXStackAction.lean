module

public import FourTermBound.DVXStackInsert
public import FourTermBound.DVIntegralAction
public import FourTermBound.DVFractionProduct

@[expose] public section

/-!
# The stacked inserted map on rational vectors

Written by Claude (step C7 for `SampleContacts`, part a2 of the plan in the
work log). Astra's `Phase.IntegralAction` describes an inserted map on
rational vectors by two additive integer maps. For the stacked inserted map
of DS section 3 these maps are explicit in the frozen variables `z`: the
horizontal one does not depend on `z`, and the central one is the integer
evaluation `evInt z`. Hence the product of an inserted rational vector with
a rational right factor is one rational point whose numerators are written
out (`stack_right`); the frozen variables enter the central numerator only
through `evInt z`, linearly.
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

variable {m' d k : ℕ} {H₀ : AddSubgroup (Vec k)}
  {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

lemma frac_one {D : ℕ} (y : Pt D) : DQ.frac 1 y = asReal y := by
  funext i
  simp [DQ.frac,asReal]

/-- The central integer map of the stacked inserted map is the evaluation. -/
lemma action_central {z : Pt m'} {hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀}
    (C : Phase.IntegralAction (stackInsertion z q hi)) (y : Pt (d + k * (m' + 1)))
    (i : Fin k) : C.Z y i = evInt z y (Fin.natAdd d i) := by
  have h := C.value 1 y
  rw [frac_one,stackInsertion_apply,evStack_int] at h
  have h3 : asReal (evInt z y) (Fin.natAdd d i) = (DQ.pair 1 (C.X y) (C.Z y)).2 i :=
    congrFun (congrArg Prod.snd h) i
  have h4 : ((evInt z y (Fin.natAdd d i) : ℤ) : ℝ) = ((C.Z y i : ℤ) : ℝ) := by
    simpa [DQ.pair,DQ.frac,asReal] using h3
  exact_mod_cast h4.symm

/-- The horizontal integer map of the stacked inserted map does not depend
on the frozen variables. -/
lemma action_horizontal {z z' : Pt m'} {hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀}
    (C : Phase.IntegralAction (stackInsertion z q hi))
    (C' : Phase.IntegralAction (stackInsertion z' q hi)) (y : Pt (d + k * (m' + 1))) :
    C.X y = C'.X y := by
  have h := C.value 1 y
  have h' := C'.value 1 y
  rw [frac_one,stackInsertion_apply,evStack_int] at h h'
  have e0 : (fun j : Fin d => asReal (evInt z y) (Fin.castAdd k j)) =
      fun j : Fin d => asReal (evInt z' y) (Fin.castAdd k j) := by
    funext j
    simp only [asReal,evInt,Fin.append_left]
  have e : (DH.expand k q K₀ (asReal (evInt z y))).1 =
      (DH.expand k q K₀ (asReal (evInt z' y))).1 := by
    show K₀ ((q:ℝ) • fun j : Fin d => asReal (evInt z y) (Fin.castAdd k j)) =
      K₀ ((q:ℝ) • fun j : Fin d => asReal (evInt z' y) (Fin.castAdd k j))
    rw [e0]
  have h1 : (DH.expand k q K₀ (asReal (evInt z y))).1 = DQ.frac 1 (C.X y) :=
    congrArg Prod.fst h
  have h1' : (DH.expand k q K₀ (asReal (evInt z' y))).1 = DQ.frac 1 (C'.X y) :=
    congrArg Prod.fst h'
  have e2 : DQ.frac 1 (C.X y) = DQ.frac 1 (C'.X y) := h1.symm.trans (e.trans h1')
  rw [frac_one,frac_one] at e2
  exact Phase.asReal_inj e2

/-- The stacked inserted map on a rational vector, with the frozen
variables explicit. -/
theorem stack_value {L : ℝ} (hk : DH.Param K₀ L) (z : Pt m')
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (C₀ : Phase.IntegralAction (stackInsertion (0 : Pt m') q hi)) (p' : ℕ)
    (y : Pt (d + k * (m' + 1))) :
    (stackInsertion z q hi).J (DQ.frac p' y) =
      DQ.pair p' (C₀.X y) (fun i => evInt z y (Fin.natAdd d i)) := by
  obtain ⟨C⟩ := Phase.action (stackInsertion z q hi) (stack_integral hk z hi)
  rw [C.value,action_horizontal C C₀ y]
  congr 1
  funext i
  exact action_central C y i

/-- The product of an inserted rational vector and a rational right factor
as one rational point. -/
theorem stack_right {L : ℝ} (hk : DH.Param K₀ L) (z : Pt m')
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (C₀ : Phase.IntegralAction (stackInsertion (0 : Pt m') q hi)) {Q' q₁ : ℕ}
    (hQ : 0 < Q') (hq : 0 < q₁) (y : Pt (d + k * (m' + 1))) (U : Pt d) (Vv : Pt k) :
    F.G.prod ((stackInsertion z q hi).J (DQ.frac Q' y)) (DQ.pair q₁ U Vv) =
      DQ.pair (Q' * q₁) (Phase.merge Q' q₁ (C₀.X y) U)
        (Phase.merge Q' q₁ (fun i => evInt z y (Fin.natAdd d i)) Vv +
          DQ.intCross F.G (C₀.X y) U) := by
  rw [stack_value hk z hi C₀]
  exact Phase.product_at F.G hQ hq _ _ _ _

end DX
end FourTerm
