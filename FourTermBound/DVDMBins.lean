module

public import FourTermBound.DVDMActive

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



def bins (d : ℕ) := Fintype.piFinset (fun _ : Fin d => Icc (-4:ℤ) 4)

lemma bins_card : (bins d).card = 9^d := by
  simp [bins,Fintype.card_piFinset,Int.card_Icc]

def code (x : Vec d) : Pt d := fun i => ⌊4*x i⌋

lemma code_close {x y : Vec d} (h : code x = code y) (i : Fin d) : |x i-y i| ≤ 1/4 := by
  have he : ⌊4*x i⌋ = ⌊4*y i⌋ := congrFun h i
  have hf := congrArg (fun j : ℤ => (j:ℝ)) he
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le (4*x i), Int.floor_le (4*y i),
    Int.lt_floor_add_one (4*x i),Int.lt_floor_add_one (4*y i),hf]

lemma code_mem {x : Vec d} (h : Bounded x 1) : code x ∈ bins d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_Icc.mpr
  have he := abs_le.mp (h i)
  change (-4:ℤ) ≤ ⌊4*x i⌋ ∧ ⌊4*x i⌋ ≤ (4:ℤ)
  rw [Int.le_floor,Int.floor_le_iff]
  push_cast
  constructor <;> linarith only [he]

lemma Setup.code_active (S : Setup p w U m k) (hv : 0 < chartWidth (B p) w)
    {i : Pt I.n} (hi : S.active i) : code (S.localArg i) ∈ bins d := by
  apply code_mem
  intro j
  rw [Setup.localArg,arg,abs_div,abs_of_pos hv]
  exact (div_le_one hv).mpr (hi j)

lemma code_recenter {v : ℝ} (hv : 0 < v) {x y c : Vec d}
    (h : code (DM.read v c x) = code (DM.read v c y)) :
    cutoff (DM.read v y x) = 1 := by
  apply cutoff_flat
  intro i
  have hh := code_close h i
  simp only [DM.read,arg,Pi.sub_apply,← sub_div,abs_div,abs_of_pos hv] at hh ⊢
  apply le_trans _ hh
  apply div_le_div_of_nonneg_right _ hv.le
  apply (Pack.residual_le _ (nearest (x i - c i) - nearest (y i - c i))).trans
  rw [Int.cast_sub,residual,residual]
  exact le_of_eq (congrArg (fun r : ℝ => |r|) (by ring))

end DT
end FourTerm
