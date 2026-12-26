module

public import FourTermBound.DVDCBlend

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

variable {H L : ℝ}

def order (H L : ℝ) := 2*⌈H*L⌉₊
def depth (H L : ℝ) := (10*H*L)^2

variable (hh : 2 ≤ H) (hl : 2 ≤ L)
include hh hl

lemma size : H ≤ H*L ∧ L ≤ H*L :=
  ⟨le_mul_of_one_le_right (by positivity) (by linarith only [hl]),
    le_mul_of_one_le_left (by positivity) (by linarith only [hh])⟩

omit hh hl in
lemma order_low : H*L ≤ (order H L:ℝ) := by
  rw [order,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.le_ceil (H*L),Nat.cast_nonneg (α:=ℝ) ⌈H*L⌉₊]

lemma order_high : (order H L:ℝ) ≤ 4*(H*L) := by
  rw [order,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ H*L by positivity),hh,(size hh hl).1]

lemma order_pos : 0 < order H L := Nat.cast_pos (α:=ℝ) |>.mp
  ((show 0 < H*L by positivity).trans_le (order_low (H:=H) (L:=L)))

omit hh hl in
lemma order_even (H L : ℝ) : Even (order H L) := ⟨_,two_mul _⟩

lemma room : 2*H + (order H L:ℝ)*(2*L) ≤ depth H L := by
  obtain ⟨h₁,h₂⟩ := size hh hl
  have hp : 1 ≤ H*L := by linarith only [h₁,hh]
  have hu := mul_le_mul (order_high hh hl) (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)
  unfold depth
  linarith only [hu,h₁,hp,mul_le_mul_of_nonneg_right hp (show 0 ≤ H*L by positivity)]

lemma broad : 2 ≤ depth H L ∧ (order H L:ℝ) ≤ depth H L := by
  have he := room hh hl
  have hn : 0 ≤ (order H L:ℝ) := Nat.cast_nonneg _
  have ht := mul_le_mul_of_nonneg_left hl hn
  constructor <;> linarith only [he,ht,hn,hh]

lemma longer : H + ((order H L*order H L:ℕ):ℝ)*(2*L) ≤ (depth H L)^2 := by
  rw [Nat.cast_mul]
  have hn : 0 ≤ (order H L:ℝ) := Nat.cast_nonneg _
  have hv := (broad hh hl).2
  have ht : 1 ≤ (order H L:ℝ) := by exact_mod_cast order_pos hh hl
  linarith only [mul_le_mul_of_nonneg_left (room hh hl) hn,
    mul_le_mul_of_nonneg_right hv (show 0 ≤ depth H L from hn.trans hv),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ H by positivity),hh]

end DC
end FourTerm
