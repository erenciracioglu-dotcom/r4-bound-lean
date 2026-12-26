module

public import FourTermBound.DVDet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Matrix

/-- Equation rows completed to an invertible integer matrix.
Only the rows outside free currently impose constraints. -/
structure Frame (d : ℕ) where
  M : Rows d
  det : M.det ≠ 0
  free : Finset (Fin d)

namespace Frame
variable {d : ℕ} {x : ℝ}

def start (d : ℕ) : Frame d := ⟨1,by simp,univ⟩

def space (S : Frame d) : Kernel d :=
  ⟨fun i => if i ∈ S.free then 0 else S.M i⟩

def good (S : Frame d) (x : ℝ) := ∀ i, smallRow (S.M i) (exp x)

lemma start_good (hx : 0 ≤ x) : (start d).good x := by
  intro i j
  simp only [start,Matrix.one_apply]
  split <;> simp [one_le_exp_iff.mpr hx,(exp_pos x).le]

lemma height {S : Frame d} (h : S.good x) : S.space.height (exp x) := by
  intro i j
  simp only [space]
  split
  · simp [(exp_pos x).le]
  · exact h i j

lemma mem (S : Frame d) (z : Fin d → ℝ) :
    S.space.mem z ↔ ∀ i, i ∉ S.free → rowValue (S.M i) z = 0 := by
  refine ⟨fun h i hi => ?_,fun h i => ?_⟩
  · simpa only [space,ite_eq_right hi] using h i
  · by_cases hi : i ∈ S.free
    · simp [space,hi,rowValue]
    · simpa only [space,ite_eq_right hi] using h i hi

lemma pivot (S : Frame d) (b : Pt d) (h : ∃ z, S.space.mem z ∧ rowValue b z ≠ 0) :
    ∃ i ∈ S.free, (S.M.updateRow i b).det ≠ 0 := by
  obtain ⟨z,hz,hb⟩ := h
  have hn := mul_ne_zero (by exact_mod_cast S.det : (S.M.det:ℝ) ≠ 0) hb
  rw [← cramer_row] at hn
  by_contra! h
  apply hn
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ S.free
  · rw [h i hi,Int.cast_zero,zero_mul]
  · rw [(S.mem z).mp hz i hi,mul_zero]

end Frame

variable {d : ℕ} {k : ℝ} {S T : Frame d} {b v : Pt d} {q : ℤ}

def project (v : Pt d) (q : ℤ) (b : Pt d) (z : Fin d → ℝ) (i : Fin d) :=
  z i - (v i:ℝ)/q * rowValue b z

lemma row_project (a : Pt d) (v : Pt d) (q : ℤ) (b : Pt d) (z : Fin d → ℝ) :
    rowValue a (project v q b z) =
      rowValue a z - rowValue a (fun i => v i) / q * rowValue b z := by
  simp only [project,rowValue,mul_sub,sum_sub_distrib,div_eq_mul_inv,sum_mul]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => by ring)

structure Reduction (S T : Frame d) (b v : Pt d) (q : ℤ) (k : ℝ) : Prop where
  good : T.good k
  drop : T.free.card + 1 = S.free.card
  nonzero : q ≠ 0
  height : |(q:ℝ)| ≤ exp (2*k^2)
  bound : smallRow v (exp (2*k^2))
  maps : ∀ z, S.space.mem z → T.space.mem (project v q b z)

theorem reduce_row (hk : 0 ≤ k) (hd : (d:ℝ) ≤ k) (hh : S.good k)
    (hb : smallRow b (exp k)) (h : ∃ z, S.space.mem z ∧ rowValue b z ≠ 0) :
    ∃ (T : Frame d) (v : Pt d) (q : ℤ), Reduction S T b v q k := by
  obtain ⟨i,hi,he⟩ := S.pivot b h
  let T : Frame d := ⟨S.M.updateRow i b,he,S.free.erase i⟩
  let v : Pt d := fun j => T.M.adjugate j i
  have hg : T.good k := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [T,updateRow_self] using hb
    · simpa only [T,updateRow_ne hj] using hh j
  refine ⟨T,v,T.M.det,hg,card_erase_add_one hi,T.det,det_cost hk hd hg,
    fun j => adj_cost hk hd hg j i,?_⟩
  intro z hz
  rw [Frame.mem]
  intro j hj
  rw [row_project]
  change _ - rowValue (T.M j) (fun r => T.M.adjugate r i) / (T.M.det:ℝ) * rowValue b z = 0
  rw [adj_column]
  by_cases hj' : j = i
  · subst j
    rw [ite_eq_left rfl,div_self (by exact_mod_cast T.det),one_mul]
    simp only [T,updateRow_self,sub_self]
  · have hf : j ∉ S.free := fun ha => hj (mem_erase.mpr ⟨hj',ha⟩)
    rw [ite_eq_right hj',zero_div,zero_mul,sub_zero]
    simpa only [T,updateRow_ne hj'] using (S.mem z).mp hz j hf

end DK
end FourTerm
