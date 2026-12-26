module

public import FourTermBound.DVColumnProject
public import FourTermBound.DVDISlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {V : Progressions n}
variable {I : Box} {U : Progressions I.n}

def block (V : Progressions n) (e : Fin m → Fin n) : Progressions m where
  step := V.step
  positive := V.positive
  base i := V.base (e i)
  len i := V.len (e i)
  nonempty i := V.nonempty (e i)

lemma slice_long (h : DI.Slice b I U) {e : Fin m → Fin I.n} (he : ∀ k, I.H (e k) = L) :
    Long (block U e) L b := by
  constructor
  · intro k
    rw [← he k]
    exact h.at_axis (e k)
  intro k
  rw [← he k]
  exact h.length (e k)

lemma sample (V : Progressions n) {e : Fin m → Fin n} (he : Function.Injective e)
    (P : Table m j → Prop) :
    freq (cubes j V) (fun X => P (X ∘ e)) = freq (cubes j (block V e)) P :=
  avg.projection (fun i => choices j (V.axis i)) (present j V) he
    (fun X => if P X then 1 else 0)

/-- DOcount §2. The index tail on the 32 designated long axes
of any actual slice. Rank failure is handled by the determinant event. -/
theorem slice_index (h : DI.Slice b I U) (hb : 100 ≤ b) (hj : j ≤ 3)
    {e : Fin 32 → Fin I.n} (hi : Function.Injective e) (he : ∀ k, I.H (e k) = L) :
    freq (cubes j U) (fun X => Full (select (rows X) e) ∧
      exp (b^4) < (index (select (rows X) e):ℝ)) ≤ exp (-700*b) := by
  have hL : 0 < L := by rw [← he 0]; exact I.pos _
  exact (sample U hi (large (j:=j) b)).trans_le (index_bound (slice_long h he) hb hL hj)

end Count
end Cubes

end FourTerm
