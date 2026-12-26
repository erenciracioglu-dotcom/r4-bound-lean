module

public import FourTermBound.DVPieceCount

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

lemma span (hv : DI.Slice a I V) {i : Fin I.n} (hn : 2 ≤ V.len i) :
    (V.len i:ℝ)*V.step ≤ 2*I.H i := by
  have hh := hv.last i
  have h₀ := (hv.base i).1
  have ht : (1:ℤ) ≤ (V.len i:ℤ)-1 := by omega
  have he := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg V.step)
  have hl : (V.len i:ℤ)*V.step ≤ 2*I.H i := by linarith only [hh,h₀,he]
  exact_mod_cast hl

lemma small_width (hv : DI.Slice a I V) {i : Fin I.n}
    (he : q*(P.group i).len*M ≤ V.len i) :
    ((P.piece x).len i:ℝ)*(P.piece x).step ≤ 2*I.H i/(M:ℝ) := by
  have hm : 2 ≤ M := by linarith only [P.large]
  have hn : 2 ≤ V.len i := hm.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos
    P.step (P.group i).positive)).trans he)
  have ht : (q:ℝ) * (P.group i).len * M ≤ V.len i := by exact_mod_cast he
  rw [le_div_iff₀ (by positivity)]
  simp only [piece,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) V.step),span hv hn]

lemma long_width (hv : DI.Slice a I V) {i : Fin I.n} (hh : M^4 ≤ V.len i) :
    ((P.piece x).len i:ℝ)*(P.piece x).step ≤ 2*I.H i/(M:ℝ) :=
  P.small_width hv ((P.group i).mesh.resolve_left fun h => h.1.not_ge hh)

lemma pair {i : Fin I.n} {z w : ℤ} (hz : z ∈ (P.piece x).axis i)
    (hw : w ∈ (P.piece x).axis i) :
    (q:ℤ) ∣ z-w ∧ (z = w ∨ (M ≤ V.len i ∧ q*(P.group i).len*M ≤ V.len i)) := by
  obtain ⟨r,hr,rfl⟩ := P.index hz
  obtain ⟨s,hs,rfl⟩ := P.index hw
  refine ⟨⟨(V.step:ℤ)*((r:ℤ)-s),by push_cast; ring⟩,?_⟩
  rcases (P.group i).mesh with ⟨_,hl⟩|hl
  · left
    rw [show r = s by omega]
  right
  exact ⟨(Nat.le_mul_of_pos_left _ (Nat.mul_pos P.step (P.group i).positive)).trans hl,hl⟩

end Plan
end DN.Parts
end FourTerm
