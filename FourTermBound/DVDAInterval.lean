module

public import FourTermBound.DVDASpine
public import FourTermBound.DVDGPadded

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

def cell (I : Box) (p : Padded I) (i : Fin I.n) : Fin 4 :=
  ⟨(p i).val / I.H i,(Nat.div_lt_iff_lt_mul (I.pos i)).mpr (ZMod.val_lt _)⟩

def tile (I : Box) (p : Padded I × Padded I) := (cell I p.1,cell I p.2)

def take (I : Box) (p : Padded I) : Pt I.n := fun i => (p i).val

lemma project (I : Box) (p : Padded I) : pad I (take I p) = p := by
  ext i
  rw [pad_apply,take,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma cell_close {p q : Padded I} (h : cell I p = cell I q) (i : Fin I.n) :
    |take I p i - take I q i| < (I.H i:ℤ) := by
  have he : (p i).val/I.H i = (q i).val/I.H i := congrArg Fin.val (congrFun h i)
  have hx := Nat.mod_add_div (p i).val (I.H i)
  rw [he] at hx
  have hy := Nat.mod_add_div (q i).val (I.H i)
  have hp := Nat.mod_lt (p i).val (I.pos i)
  have hq := Nat.mod_lt (q i).val (I.pos i)
  rw [take,take,abs_lt]
  omega

lemma tile_cost (h : (I.n:ℝ) ≤ t) :
    (Fintype.card ((Fin I.n → Fin 4) × (Fin I.n → Fin 4)):ℝ) ≤ exp (8*t) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  have hp : (4:ℝ)^I.n ≤ exp ((I.n:ℝ)*4) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 4]) _
  apply (mul_self_le_mul_self (by positivity) hp).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h]

end DG.Model
end FourTerm
