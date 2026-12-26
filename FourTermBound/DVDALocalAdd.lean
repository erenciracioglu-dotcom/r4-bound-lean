module

public import FourTermBound.DVDADoubling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

open DG.Progression
variable {M : Fin d → ℕ} {u v : Pt d} {i : Fin d} {g : Pt d → G}

def LocalAdd (M : Fin d → ℕ) (g : Pt d → G) :=
  ∀ x ∈ box M 16, ∀ y ∈ box M 16, x+y ∈ box M 16 → g (x+y) = g x + g y

lemma along {z : ℤ} (hz : |(z:ℝ)| ≤ 16*M i) : z • axis i ∈ box M 16 := by
  apply mem.mpr
  intro j
  by_cases he : i = j
  · subst j
    simpa [axis] using hz
  simp [axis,Ne.symm he]

lemma LocalAdd.zero (h : LocalAdd M g) : g 0 = 0 := by
  have hz := has_zero M (by norm_num : (0:ℝ) ≤ 16)
  simpa using h 0 hz 0 hz (by simpa using hz)

lemma LocalAdd.on_axis (h : LocalAdd M g) (hm : ∀ i, 0 < M i) (z : ℤ)
    (hz : |(z:ℝ)| ≤ 16*M i) : g (z • axis i) = z • g (axis i) := by
  have hi : axis i ∈ box M 16 := by
    have hp : (1:ℝ) ≤ M i := by exact_mod_cast hm _
    have he := along (M:=M) (i:=i) (z:=1) (by norm_num; linarith)
    rwa [one_smul] at he
  induction z using Int.induction_on with
  | zero => simp [h.zero]
  | succ z ih =>
    have hs := along hz
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity)] at hz
    have hl : |((z:ℤ):ℝ)| ≤ 16*M i := by rw [Int.cast_natCast,Nat.abs_cast]; linarith
    rw [add_smul,one_smul] at hs
    rw [add_smul,one_smul,h _ (along hl) _ hi hs,ih hl,add_smul,one_smul]
  | pred z ih =>
    have hs := along hz
    rw [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast] at hz
    have hl : |((-(z:ℤ):ℤ):ℝ)| ≤ 16*M i := by
      rw [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast]
      linarith only [abs_le.mp hz]
    rw [sub_smul,one_smul] at hs ⊢
    have he := h _ hs _ hi (by rw [sub_add_cancel]; exact along hl)
    rw [sub_add_cancel,ih hl] at he
    rw [sub_smul,one_smul]
    exact eq_sub_of_add_eq he.symm

lemma partial_mem (hv : v ∈ box M 16) (s : Finset (Fin d)) :
    (∑ i ∈ s, v i • axis i) ∈ box M 16 := by
  apply mem.mpr
  intro j
  have he : (∑ i ∈ s, v i • axis i) j = if j ∈ s then v j else 0 := by
    rw [Finset.sum_apply]
    simp [axis,Pi.single_apply]
  rw [he]
  split
  · exact mem.mp hv _
  simp

lemma LocalAdd.expand (h : LocalAdd M g) (hm : ∀ i, 0 < M i) (hv : v ∈ box M 16) :
    g v = ∑ i, v i • g (axis i) := by
  have he (s : Finset (Fin d)) :
      g (∑ i ∈ s, v i • axis i) = ∑ i ∈ s, v i • g (axis i) := by
    induction s using Finset.induction_on with
    | empty => simp [h.zero]
    | @insert i s hi ih =>
      have hs := partial_mem hv (insert i s)
      rw [sum_insert hi] at hs
      rw [sum_insert hi,sum_insert hi,h _ (along (mem.mp hv i)) _ (partial_mem hv s) hs,
        ih,h.on_axis hm (v i) (mem.mp hv i)]
  simpa only [← split_point] using he univ

end DA.Model
end FourTerm
