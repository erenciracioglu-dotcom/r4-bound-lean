module

public import FourTermBound.DVDNInto

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

/-- The last two blocks are large then small in the box,
small then large in the DQ interfaces. -/
def reindex (m s n : ℕ) : DQ.Args m s n → Fin (m+(n+s)) :=
  Sum.elim (Fin.castAdd (n+s)) (Sum.elim
    (fun j => Fin.natAdd m (Fin.natAdd n j))
    (fun j => Fin.natAdd m (Fin.castAdd s j)))

theorem reindex_sum {s : ℕ} {α : Type} [AddCommMonoid α] (g : Fin (m+(n+s)) → α) :
    ∑ j : DQ.Args m s n, g (reindex m s n j) = ∑ j, g j := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [reindex,Sum.elim_inl,Sum.elim_inr]
  rw [add_comm (∑ j : Fin s, _)]

theorem reindex_apply {s : ℕ} (r : Pt m) (u : Pt s) (v : Pt n) (j : DQ.Args m s n) :
    Fin.append r (Fin.append v u) (reindex m s n j) = DQ.args r u v j := by
  rcases j with j|j|j <;> simp [reindex,DQ.args]

namespace Spatial
variable (R : Spatial A)

def line (i : Fin I.n) : DQ.Line (DQ.Args A.longs A.small.n A.large.n) :=
  ⟨R.base i,R.col i ∘ reindex _ _ _⟩

theorem eval (r : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n) (i : Fin I.n) :
    (R.line i).eval (DQ.args r u v) = R.site (Fin.append r (Fin.append v u)) i := by
  change R.base i + ∑ j, R.col i (reindex A.longs A.small.n A.large.n j) *
    DQ.args r u v j = R.base i + ∑ j, R.col i j * Fin.append r (Fin.append v u) j
  simp_rw [← reindex_apply]
  exact congrArg (R.base i + ·) (reindex_sum (m:=A.longs) (n:=A.large.n) (s:=A.small.n)
    fun j => R.col i j * Fin.append r (Fin.append v u) j)

end Spatial
end DN
end FourTerm
