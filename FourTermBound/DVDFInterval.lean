module

public import FourTermBound.DVDICell

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DF.Mesh
variable {I : Box} {g h j t x y : ℕ} {a b : ℝ}


/-- Merge a possible final short interval with its predecessor. -/
def tag (g h x : ℕ) := min (x/g) (h/g-1)
def right (g h j : ℕ) := if j+1 < h/g then (j+1)*g else h
def len (g h j : ℕ) := right g h j - j*g

lemma fits (hg : 0 < g) (hh : g ≤ h) (x : ℕ) : tag g h x < h/g := by
  have he : 0 < h/g := Nat.div_pos hh hg
  unfold tag
  omega

lemma bounds (hg : 0 < g) (hj : j < h/g) :
    j*g+g ≤ right g h j ∧ right g h j ≤ h ∧ right g h j ≤ j*g+2*g := by
  have he : (j+1)*g ≤ h := (Nat.le_div_iff_mul_le hg).mp hj
  rw [Nat.add_mul,one_mul] at he
  rw [right]
  split
  · rw [add_mul,one_mul]
    omega
  next hk =>
    have hd : h/g = j+1 := by omega
    have hm := Nat.mod_add_div h g
    rw [hd,mul_add,mul_one,mul_comm g j] at hm
    have ht := Nat.mod_lt h hg
    omega

lemma size (hg : 0 < g) (hj : j < h/g) :
    g ≤ len g h j ∧ len g h j ≤ 2*g := by
  have hh := bounds hg hj
  unfold len
  omega

lemma class_iff (hg : 0 < g) (hj : j < h/g) :
    x < h ∧ tag g h x = j ↔ j*g ≤ x ∧ x < j*g+len g h j := by
  have hh := bounds hg hj
  have he : j*g + len g h j = right g h j := by unfold len; omega
  have h₁ : j ≤ x/g ↔ j*g ≤ x := Nat.le_div_iff_mul_le hg
  have h₂ : x/g < j+1 ↔ x < (j+1)*g := Nat.div_lt_iff_lt_mul hg
  rw [he,tag]
  unfold right at hh ⊢
  split <;> split_ifs at hh <;> omega

lemma int_iff (hg : 0 < g) (hj : j < h/g) (z : ℤ) :
    (0 ≤ z ∧ z < h) ∧ tag g h z.toNat = j ↔
      ∃ k ∈ Ico (0:ℤ) (len g h j:ℤ), (↑(j*g:ℕ):ℤ) + k = z := by
  have he := class_iff (x:=z.toNat) hg hj
  constructor
  · intro hz
    have hh := he.mp ⟨by omega,hz.2⟩
    exact ⟨z-↑(j*g:ℕ),mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rintro ⟨k,hk,hz⟩
  have hh := mem_Ico.mp hk
  have ht := he.mpr ⟨by omega,by omega⟩
  exact ⟨by omega,ht.2⟩

end DF.Mesh
end FourTerm
