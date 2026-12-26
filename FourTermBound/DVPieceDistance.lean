module

public import FourTermBound.DVPieceWidth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {I : Box} {q M : ℕ} {V : Progressions I.n} {a b : ℝ}
namespace Plan
variable (P : Plan V q M) {x y : Fin I.n → ℕ}

lemma axis_motion {i : Fin I.n} {z w : ℤ} (hz : z ∈ V.axis i) (hw : w ∈ V.axis i) :
    (z:ℝ) - w ≤ (V.len i:ℝ) * V.step := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
  have he := mul_le_mul_of_nonneg_left
    ((mem_Ico.mp hr).2.le.trans (le_add_of_nonneg_right (mem_Ico.mp hs).1))
    (Int.natCast_nonneg V.step)
  have hl : (V.base i + (V.step:ℤ)*r) - (V.base i + (V.step:ℤ)*s) ≤ V.len i * (V.step:ℤ) :=
    by linarith only [he]
  exact_mod_cast hl

lemma distance (hv : DI.Slice a I V) {i : Fin I.n} {z w : ℤ}
    (hz : z ∈ (P.piece x).axis i) (hw : w ∈ (P.piece x).axis i) :
    (q:ℤ) ∣ z-w ∧ |(z:ℝ)-w| ≤ 2*I.H i/(M:ℝ) ∧ (I.H i < M → z = w) := by
  obtain ⟨hd,ht⟩ := P.pair hz hw
  refine ⟨hd,?_⟩
  rcases ht with rfl|⟨hh,he⟩
  · rw [sub_self,abs_zero]
    exact ⟨by positivity,fun _ => rfl⟩
  have h₁ := P.small_width (x:=x) hv he
  refine ⟨abs_le.mpr ⟨?_,(axis_motion hz hw).trans h₁⟩,?_⟩
  · linarith only [(axis_motion hw hz).trans h₁]
  exact fun h => False.elim (h.not_ge (hh.trans (hv.len i)))

end Plan
end DN.Parts
end FourTerm
