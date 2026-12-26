module

public import FourTermBound.DVGoodLong
public import FourTermBound.DVDNDrawn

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

namespace Chart
variable (A : Chart p w U)
variable {j : ℕ}
open Cubes Cubes.Count

set_option exponentiation.threshold 800 in
lemma six (h : 100 ≤ B p) : 6 ≤ realPairs p := by
  have ht : 2 ≤ p := by
    by_contra! hh
    have hp : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    have he : B p ≤ 1 := by rw [B]; exact pow_le_one₀ (Nat.cast_nonneg _) hp
    linarith only [he,h]
  rw [realPairs]
  exact (by decide : 6 ≤ (2:ℕ)^3).trans
    ((Nat.pow_le_pow_left ht 3).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) ht) (by decide : 3 ≤ 680)))

def assign (hj : j ≤ 3) (hp : 6 ≤ realPairs p) : Moving j → Fin (realPairs p) :=
  Fin.castLE ((show Fintype.card (Moving j) ≤ 6 by interval_cases j <;> decide).trans hp) ∘
    Fintype.equivFin _

lemma assign_inj (hj : j ≤ 3) (hp : 6 ≤ realPairs p) : Function.Injective (assign hj hp) := by
  intro x y h
  apply (Fintype.equivFin (Moving j)).injective
  exact Fin.ext (congrArg (@Fin.val (realPairs p)) h)

variable (D : Products p A.a (DS.rest p A.a))

def pairedAt (hj : j ≤ 3) (r : Fin A.a) : Moving j × Bool → Fin A.total
  | (i,false) => A.paired (D.row r (assign hj (six A.big) i))
  | (i,true) => A.paired (D.col r (assign hj (six A.big) i))

lemma paired_injective : Function.Injective A.paired := by
  intro x y h
  have he := congrArg (@Fin.val A.total) h
  rw [A.paired_idx,A.paired_idx] at he
  exact Fin.ext (Nat.add_left_cancel he)

lemma extra_injective : Function.Injective A.extra := by
  intro x y h
  have he := congrArg (@Fin.val A.total) h
  rw [A.extra_idx,A.extra_idx] at he
  exact Fin.ext (Nat.add_left_cancel he)

lemma pairedAt_inj (hj : j ≤ 3) (r : Fin A.a) : Function.Injective (A.pairedAt D hj r) := by
  rintro ⟨s,_|_⟩ ⟨t,_|_⟩ h <;> simp only [pairedAt] at h <;>
    replace h := A.paired_injective h
  · rw [assign_inj hj (six A.big) (D.rows _ _ _ _ h).2]
  · exact False.elim (D.disjoint _ _ _ _ h)
  · exact False.elim (D.disjoint _ _ _ _ h.symm)
  rw [assign_inj hj (six A.big) (D.cols _ _ _ _ h).2]

def layout (hj : j ≤ 3) : Cubes.Count.Layout A.box j A.a (T p) where
  kernel := A.extra
  kernel_inj := A.extra_injective
  kernel_size := A.extra_side
  pairs := A.pairedAt D hj
  pairs_inj := A.pairedAt_inj D hj
  pairs_size := by rintro r ⟨s,_|_⟩ <;> exact A.paired_side _

end Chart
end DN
end FourTerm
