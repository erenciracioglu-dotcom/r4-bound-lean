module

public import FourTermBound.DVClassifiedChart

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


namespace Classified
variable (R : Classified p w U.W r k o a l) (call : Call p C δ w t I f U)
local notation "v" => chartWidth (B p) w
open DT

open DN
local notation "A" => R.chart call
local notation "XX" => Classes k o a l


def kind : Fin (r+k) → Option ℝ :=
  Fin.append (fun _ => none) (fun i => some (R.base.σ (.inl i)))

lemma is_sheet (i : Fin (r+k)) (Y : ℝ) (h : R.kind i = some Y) :
    ∃ j : Fin k, i = j.natAdd r ∧ R.base.σ (.inl j) = Y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x with
  | inl j => rw [finSumFinEquiv_apply_left,kind,Fin.append_left] at h; contradiction
  | inr j =>
    rw [finSumFinEquiv_apply_right,kind,Fin.append_right,Option.some.injEq] at h
    exact ⟨j,finSumFinEquiv_apply_right _,h⟩

lemma site_read (i : Fin k) (z : Pt I.n) :
    mat (A).row (normalizedError A z) (i.natAdd r) =
      (readHeight A ((A).deck (i.natAdd r)) z:ℝ)/R.base.σ (.inl i) := by
  change mat R.row (normalizedError A z) (i.natAdd r) =
    (readHeight A (R.deck (i.natAdd r)) z:ℝ)/R.base.σ (.inl i)
  rw [R.sheet_row,deck,Fin.append_right]
  have he := (R.base.normal call (.inl i)).exact_at call R.base.pos ⟨0,Reduced.zero⟩ z
  have hv : Grid.value (chartPolys U (idCut I) 0) z =
      fun i => (U.C i).eval z - (0:Vec d) i := by
    funext i
    simp only [Grid.value,chartPolys,Quad.minus_eval,Quad.pull_eval,idCut_at]
  change DN.coordinate v _ _ (arg (Grid.value (chartPolys U (idCut I) 0) z) v) = _ at he
  rw [hv] at he
  exact he

def kinds : Kinds A where
  kind := R.kind
  size i Y h := by
    obtain ⟨j,_,rfl⟩ := R.is_sheet i Y h
    exact (R.long j).le
  coordinate i Y h z _ _ := by
    obtain ⟨j,rfl,rfl⟩ := R.is_sheet i Y h
    exact R.site_read call j z

def lottery : Lottery A (Fin k) where
  loc i := i.natAdd r
  size i := R.base.σ (.inl i)
  lower i := (R.long i).le

def presentation : Presentation A (Fin r) (Tickets A (Fin k)) where
  D := Products.fixed p (r+k)
  G := R.kinds call
  axes := R.base.axes
  M := R.base.M
  det := R.base.det
  loc := Fin.castAdd k
  X := R.base.code.offset (Lottery.words A)
  weight := (R.lottery call).weight (Products.fixed p (r+k))

def layout : (R.presentation call).Geometry XX where
  code := R.base.code
  words := Lottery.words A
  position := rfl
  deck i := by
    change R.base.code.deck i = R.deck (i.castAdd k)
    rw [deck,Fin.append_left]
  coordinate x i := by
    change R.base.axes.coords x i = mat R.row (fun j => x j / v) (i.castAdd k)
    rw [R.real_row]
    have he : v • (fun j => x j / v) = x := by
      funext j
      exact mul_div_cancel₀ _ R.base.pos.ne'
    rw [he]

end Classified
end DL
end FourTerm
