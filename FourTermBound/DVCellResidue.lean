module

public import FourTermBound.DVClosedPieces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}

namespace Plan
variable (P : Plan V q M) {x y : Fin n → ℕ}


variable {i : Fin n} {r : ℝ} {z : ℤ}

lemma old_mod (hz : ((P.piece x).step:ℤ) ∣ z - (P.piece x).base i) :
    (V.step:ℤ) ∣ z - V.base i := by
  obtain ⟨j,hj⟩ := hz
  simp only [piece,Nat.cast_mul] at hj
  exact ⟨(x i:ℤ)+q*j,by linarith only [hj]⟩

lemma pull_mod (hz : ((P.piece x).step:ℤ) ∣ z - (P.piece x).base i)
    (hz' : ((P.piece y).step:ℤ) ∣ z - (P.piece y).base i) :
    (q:ℤ) ∣ (x i:ℤ)-y i := by
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,hk⟩ := hz'
  simp only [piece,Nat.cast_mul] at hj hk
  refine ⟨k-j,?_⟩
  apply mul_left_cancel₀ (show (V.step:ℤ) ≠ 0 by exact_mod_cast V.positive.ne')
  linarith only [hj,hk]

lemma separate_cells (hx : x ∈ P.starts) (hy : y ∈ P.starts) (hi : M^4 ≤ V.len i)
    (hz : ((P.piece x).step:ℤ) ∣ z - (P.piece x).base i)
    (hz' : ((P.piece y).step:ℤ) ∣ z - (P.piece y).base i)
    (hr : Cell (P.piece x) i r) (hs : Cell (P.piece y) i r) : x i = y i :=
  ((P.group i).disjoint _ (P.at_start hx i) _ (P.at_start hy i)
    (P.pull_mod hz hz') (P.overlap hr hs) (P.overlap hs hr)).resolve_right
    fun hh => hh.2.not_ge hi

lemma keep_mod (hz : ((P.piece x).step:ℤ) ∣ z - (P.piece x).base i)
    {w : ℤ} (hw : ((P.piece x).step:ℤ) ∣ w - (P.piece x).base i) :
    (q:ℤ) ∣ z-w := by
  have he := dvd_sub hz hw
  rw [sub_sub_sub_cancel_right] at he
  exact dvd_trans (show (q:ℤ) ∣ ((P.piece x).step:ℤ) by
    rw [piece,Nat.cast_mul]
    exact dvd_mul_left _ _) he

end Plan
end DN.Parts
end FourTerm
