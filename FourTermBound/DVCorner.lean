module

public import FourTermBound.DVPhaseCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Corner
open Grid Smoothing
variable {I : Box} {g : ℕ} {ε : ℝ}

abbrev box (I : Box) (g : ℕ) (ε : ℝ) : Box where
  n := I.n
  H i := ⌊ε * I.H i / g⌋₊+1
  pos _ := Nat.succ_pos _

def sign (I : Box) (y : Pt I.n) (i : Fin I.n) : ℤ :=
  if 2*y i < (I.H i:ℤ) then 1 else -1

def shift (y : Pt I.n) (g : ℕ) : Pt I.n →+ Pt I.n where
  toFun x i := sign I y i * g * x i
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add]

lemma distance (hg : 0 < g) (hε : 0 ≤ ε) {x : Pt (box I g ε).n}
    (hx : x ∈ (box I g ε).sites) (i : Fin I.n) :
    ((g:ℤ)*x i:ℤ) ≥ 0 ∧ ((g:ℤ)*x i:ℤ) ≤ ε * (I.H i:ℝ) := by
  obtain ⟨h₁,h₂⟩ := ((box I g ε).mem _).mp hx i
  have h₃ : x i ≤ (⌊ε * I.H i / g⌋₊:ℤ) := by
    change x i < (↑(⌊ε * I.H i / g⌋₊ + 1):ℤ) at h₂
    omega
  have h₄ : (x i:ℝ) ≤ ε * I.H i / g := le_trans
    (by exact_mod_cast h₃ : (x i:ℝ) ≤ ⌊ε * I.H i / g⌋₊) (Nat.floor_le (by positivity))
  refine ⟨mul_nonneg (Int.natCast_nonneg _) h₁,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h₄

variable {y : Pt I.n}

lemma inside (hy : y ∈ I.sites) (hg : 0 < g) (hε : 0 ≤ ε) (he : ε ≤ 1/3)
    {x : Pt (box I g ε).n} (hx : x ∈ (box I g ε).sites) : y+shift (I:=I) y g x ∈ I.sites := by
  rw [Box.mem]
  intro i
  have h := (I.mem _).mp hy i
  obtain ⟨h₁,h₂⟩ := distance hg hε hx i
  have h₃ : (3:ℤ)*((g:ℤ)*x i) ≤ (I.H i:ℤ) := by
    have ht := h₂.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
    exact_mod_cast (by linarith only [ht] : 3*((↑((g:ℤ)*x i)):ℝ) ≤ I.H i)
  change 0 ≤ y i + sign I y i * g * x i ∧ y i + sign I y i * g * x i < I.H i
  unfold sign
  split <;> simp only [one_mul,neg_mul] <;> omega

def cut (hy : y ∈ I.sites) (hg : 0 < g) (hε : 0 ≤ ε) (he : ε ≤ 1/3) :
    Cut (box I g ε) I where
  base := y
  lin := shift (I:=I) y g
  into _ hx := inside hy hg hε he hx
  inj _ _ _ _ h := by
    have h' := add_left_cancel h
    funext i
    have hn : sign I y i ≠ 0 := by unfold sign; split <;> decide
    exact mul_left_cancel₀ (mul_ne_zero hn (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0)) (congrFun h' i)

lemma zero (hy : y ∈ I.sites) (hg : 0 < g) (hε : 0 ≤ ε) (he : ε ≤ 1/3) :
    (cut hy hg hε he).atPt 0 = y := by simp [cut,Cut.atPt]

lemma congruent (hy : y ∈ I.sites) (hg : 0 < g) (hε : 0 ≤ ε) (he : ε ≤ 1/3)
    (x : Pt (box I g ε).n) : Matches g ((cut hy hg hε he).atPt x) y := by
  intro i
  change (g:ℤ) ∣ y i + sign I y i * g * x i - y i
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma displacement (hy : y ∈ I.sites) (hg : 0 < g) (hε : 0 ≤ ε) (he : ε ≤ 1/3)
    {x : Pt (box I g ε).n} (hx : x ∈ (box I g ε).sites) (i : Fin I.n) :
    |((cut hy hg hε he).atPt x i:ℝ)-y i| ≤ ε*I.H i := by
  have h := distance hg hε hx i
  change |(↑(y i + sign I y i * g * x i):ℝ)-y i| ≤ _
  rw [Int.cast_add,add_sub_cancel_left,mul_assoc,Int.cast_mul,abs_mul,
    abs_of_nonneg (by exact_mod_cast h.1 : (0:ℝ) ≤ ↑((g:ℤ)*x i))]
  have ha : |(sign I y i:ℝ)| = 1 := by unfold sign; split <;> norm_num
  rw [ha,one_mul]
  exact h.2

end Corner
end FourTerm
