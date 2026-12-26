module

public import FourTermBound.DVReducedSheets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


abbrev Classes (k o a l : ℕ) := Fin k ⊕ Fin o ⊕ Fin a ⊕ Fin l

structure Classified (p : ℕ) (w : ℝ) {d : ℕ} (W : Kernel d) (r k o a l : ℕ) where
  base : Reduced p w W r (Classes k o a l)
  long : ∀ i, (T p:ℝ)^1000 < base.σ (.inl i)
  omitAxis : ∀ i, base.σ (.inr (.inl i)) < exp (10*B p)
  usable : ∀ i, exp (10*B p) ≤ base.σ (.inr (.inr i)) ∧
    base.σ (.inr (.inr i)) ≤ (T p:ℝ)^1000
  up : ∀ i, exp (B p^100000) < base.σ (.inr (.inr (.inl i)))
  down : ∀ i, base.σ (.inr (.inr (.inr i))) ≤ exp (B p^100000)


namespace Classified
variable (R : Classified p w U.W r k o a l) (call : Call p C δ w t I f U)
local notation "v" => chartWidth (B p) w
open DT


def row : Fin (r+k) → Vec d := Fin.append R.base.rowR (fun i => R.base.rowS (.inl i))
def col : Fin (r+k) → Vec d := Fin.append R.base.colR (fun i => R.base.colS (.inl i))
def deck : Fin (r+k) → Pt d := Fin.append R.base.code.deck (fun i => R.base.code.sheet (.inl i))

lemma real_row (i : Fin r) (z : Vec d) :
    mat R.row z (i.castAdd k) = R.base.axes.coords (v • z) i := by
  simp only [mat,row,Fin.append_left]
  exact R.base.evalR i z

lemma sheet_row (i : Fin k) (z : Vec d) :
    mat R.row z (i.natAdd r) = DN.coordinate v (R.base.code.sheet (.inl i))
      (R.base.σ (.inl i)) z := by
  simp only [mat,row,Fin.append_right]
  exact R.base.evalS _ z

lemma inverse (i j : Fin (r+k)) :
    mat R.row (R.col i) j = if i=j then 1 else 0 := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective j
  simp only [Equiv.apply_eq_iff_eq]
  cases x <;> cases y <;> simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,mat,col,row,Fin.append_left,
    Fin.append_right,R.base.evalRR,R.base.evalRS,R.base.evalSR,R.base.evalSS]

include call

lemma bounded (i : Fin (r+k)) : Bounded (R.col i) 2 := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl j => rw [finSumFinEquiv_apply_left,col,Fin.append_left];exact R.base.smallR j
  | inr j =>
    rw [finSumFinEquiv_apply_right,col,Fin.append_right]
    exact R.base.smallS _ ((Reduced.active call).trans (R.long j).le)

lemma lifts (i : Fin (r+k)) : DT.DL.Lifts U.W v (exp (3*E p)) (R.col i) := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl j => rw [finSumFinEquiv_apply_left,col,Fin.append_left];exact R.base.liftR j
  | inr j =>
    rw [finSumFinEquiv_apply_right,col,Fin.append_right]
    exact R.base.liftS _ ((Reduced.tall call).trans (R.long j).le)

lemma sheet_lip (i : Classes k o a l) :
    Lip (DN.coordinate v (R.base.code.sheet i) (R.base.σ i)) (exp (B p^10)) :=
  (R.base.normal call i).lip R.base.pos (R.base.positive i) (exp_monotone
    (pow_le_pow_right₀ (by linarith only [call.forecast.large]) (by decide : 6 ≤ 10)))

lemma norm (i : Fin (r+k)) : Lip (fun z => mat R.row z i) (exp (B p^10)) := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl j =>
    simp only [finSumFinEquiv_apply_left,R.real_row]
    exact R.base.lipR j call.forecast.large
  | inr j =>
    simp only [finSumFinEquiv_apply_right,R.sheet_row]
    exact R.sheet_lip call _

end Classified
end DL
end FourTerm
