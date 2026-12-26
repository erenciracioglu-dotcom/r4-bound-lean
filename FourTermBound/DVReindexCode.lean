module

public import FourTermBound.DVSortSheets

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


variable {η : Type} {S : RealAxes W (Fin r)} {M : Matrix (Fin r) (Fin r) ℝ}


def reorder (e : η ≃ χ) : (η → ℝ) →ₗ[ℝ] (χ → ℝ) where
  toFun x i := x (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma reorder_lift (e : η ≃ χ) (z : χ → ℤ) :
    reorder e (lift (fun i => z (e i))) = lift z := by
  funext j
  change (z (e (e.symm j)):ℝ) = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma reorder_unit (e : η ≃ χ) (i : η) :
    reorder e (basisVector i) = basisVector (e i) := by
  funext j
  change basisVector i (e.symm j) = basisVector (e i) j
  simp only [basisVector,Equiv.symm_apply_eq]

def Code.order (D : Code S M χ) (e : η ≃ χ) : Code S M η where
  deck := D.deck
  sheet i := D.sheet (e i)
  drift := D.drift.comp (reorder e)
  extra := D.extra.comp (reorder e)
  onto z b := by
    obtain ⟨h,hz,hb⟩ := D.onto (fun j => z (e.symm j)) b
    exact ⟨h,fun i => by rw [hz,Equiv.symm_apply_apply],hb⟩
  along h := by
    rw [D.along,LinearMap.comp_apply,reorder_lift e (fun a => readRow (D.sheet a) h)]
  across h := by
    rw [D.across,LinearMap.comp_apply,reorder_lift e (fun a => readRow (D.sheet a) h)]

variable [Fintype χ] [Fintype η]

def Reduced.order (R : Reduced p w W r χ) (e : η ≃ χ) : Reduced p w W r η where
  axes := R.axes
  M := R.M
  code := R.code.order e
  σ i := R.σ (e i)
  dim := by rw [Fintype.card_congr e,R.dim]
  det := R.det
  bound := ⟨R.pos,R.bound.large,fun i => R.bound.scales (e i),R.bound.along,
    fun i => R.bound.normal (e i),fun i => R.bound.sizes (e i)⟩
  along := R.along
  across i hi j := by
    change _ * |R.code.extra (reorder e (basisVector i)) j| ≤ _
    rw [reorder_unit]
    exact R.across _ hi j

theorem Reduced.classify (R : Reduced p w W r χ) :
    ∃ k o a l, Nonempty (Classified p w W r k o a l) := by
  obtain ⟨k,o,a,l,e,hk,ho,hu,ha,hl⟩ := sort R.σ p
  exact ⟨k,o,a,l,⟨⟨R.order e,hk,ho,hu,ha,hl⟩⟩⟩

end DL
end FourTerm
