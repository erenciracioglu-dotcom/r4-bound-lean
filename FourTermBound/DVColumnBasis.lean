module

public import FourTermBound.DVTrees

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

abbrev Slot (j : ℕ) := {p : Fin j × Fin j // p.1 ≤ p.2}
abbrev Code (j m : ℕ) := Slot j → Fin (m+1)

def row (c : Code j m) (i : Fin j) (t : Fin j) : ℤ :=
  if h : t ≤ i then (c ⟨(t,i),h⟩).val else 0

def Presents (H : AddSubgroup (Pt j)) (c : Code j m) :=
  ∀ i, row c i ∈ H ∧ First H i (row c i i)

variable {c : Code j m}

lemma Periods.code (h : Periods H m) : ∃ c : Code j m, Presents H c := by
  choose y hy hl hf hu using h.reduce
  let c : Code j m := fun p => ⟨(y p.val.2 p.val.1).toNat,
    by have hv := hu p.val.2 p.val.1; omega⟩
  have he (i : Fin j) : row c i = y i := by
    funext t
    by_cases ht : t ≤ i
    · simp [row,c,ht,Int.toNat_of_nonneg (hu i t).1]
    simp [row,ht,hl i t (lt_of_not_ge ht)]
  exact ⟨c,fun i => by rw [he]; exact ⟨hy i,hf i⟩⟩

lemma row_low (c : Code j m) (i : Fin j) : Low i (row c i) := by
  intro t ht
  simp [row,ht.not_ge]

lemma eliminate (h : Presents H c) (hx : x ∈ H) (hl : Low i x) :
    ∃ z : ℤ, ∀ t : Fin j, i ≤ t → (x - z • row c i) t = 0 := by
  have hf := (h i).2
  let z := x i / row c i i
  let y := x - z • row c i
  have hy : y ∈ H := H.sub_mem hx (H.zsmul_mem (h i).1 _)
  have ht : Low i y := by
    intro t hti
    simp [y,hl t hti,row_low c i t hti]
  have he : y i = x i % row c i i := by
    simp [y,z,Int.emod_def,mul_comm]
  have hu : y i < row c i i := he.trans_lt (Int.emod_lt_of_pos _ hf.1)
  have hh : 0 ≤ y i := he ▸ Int.emod_nonneg _ hf.1.ne'
  refine ⟨z,?_⟩
  intro t hit
  rcases hit.eq_or_lt with rfl|h'
  · exact le_antisymm (le_of_not_gt (fun hp => hu.not_ge (hf.2 y hy ht hp))) hh
  exact ht t h'

lemma Presents.le (h : Presents H c) (hg : ∀ i, row c i ∈ G) : H ≤ G := by
  have rec' (b : ℕ) (hb : b ≤ j) : ∀ y ∈ H, (∀ t : Fin j, b ≤ t.val → y t = 0) → y ∈ G := by
    induction b with
    | zero =>
      intro y _ hy
      have he : y = 0 := funext fun t => hy t (Nat.zero_le _)
      rw [he]
      exact G.zero_mem
    | succ b ih =>
      intro y hy ht
      let i : Fin j := ⟨b,hb⟩
      obtain ⟨z,hz⟩ := eliminate h hy (i:=i) (fun t hti => ht t hti)
      have hw := ih (Nat.le_of_succ_le hb) _ (H.sub_mem hy (H.zsmul_mem (h i).1 z)) hz
      simpa only [sub_add_cancel] using G.add_mem hw (G.zsmul_mem (hg i) z)
  exact fun y hy => rec' j le_rfl y hy (fun t ht => False.elim (t.isLt.not_ge ht))

lemma Presents.unique (h : Presents H c) (hg : Presents G c) : H = G :=
  le_antisymm (h.le (fun i => (hg i).1)) (hg.le (fun i => (h i).1))

lemma code_bound (hj : j ≤ 3) (m : ℕ) :
    Fintype.card (Code j m) ≤ (m+1)^6 := by
  have he : Fintype.card (Slot j) ≤ 6 := by interval_cases j <;> decide
  rw [Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by omega) he

end Count
end Cubes
end FourTerm
