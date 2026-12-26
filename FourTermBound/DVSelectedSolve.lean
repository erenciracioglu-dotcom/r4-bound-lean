module

public import FourTermBound.DVSelectRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

open DK Matrix
namespace Selection
variable {R : Finset (Pt m)} {S : Frame m}

variable (S : Frame m)

def inverse : Vec m →ₗ[ℝ] Vec m where
  toFun y i := (∑ j, (S.M.adjugate i j:ℝ) * y j) / S.M.det
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc',mul_sum]
    exact congrArg (· / (S.M.det:ℝ)) (sum_congr rfl fun _ _ => by ring)

lemma inverse_at (y : Vec m) (i : Fin m) :
    inverse S y i = (∑ j, (S.M.adjugate i j:ℝ)*y j) / S.M.det := rfl

theorem solves (y : Vec m) (t : Fin m) : rowValue (S.M t) (inverse S y) = y t := by
  simp only [rowValue,inverse_at,div_eq_mul_inv,mul_sum,sum_mul,← mul_assoc]
  rw [sum_comm]
  have hh (s : Fin m) :
      ∑ j, (S.M t j:ℝ) * S.M.adjugate j s * y s * (S.M.det:ℝ)⁻¹ =
        if t = s then y s else 0 := by
    rw [← sum_mul,← sum_mul]
    change rowValue (S.M t) (fun r => S.M.adjugate r s) * _ * _ = _
    rw [adj_column]
    split
    · have hn : (S.M.det:ℝ) ≠ 0 := by exact_mod_cast S.det
      field_simp
    simp
  simp_rw [hh]
  simp

def denominator := S.M.det.natAbs^2
def numerator (p : Pt m) : Pt m := fun i => S.M.det * ∑ j, S.M.adjugate i j * p j

lemma denominator_pos : 0 < denominator S := pow_pos (Int.natAbs_pos.mpr S.det) _

lemma denominator_val : (denominator S : ℝ) = (S.M.det:ℝ)^2 := by
  simp [denominator]

lemma fraction (p : Pt m) (q : ℕ) (hq : 0 < q) :
    inverse S (DQ.frac q p) = DQ.frac (denominator S * q) (numerator S p) := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  have hd : (S.M.det:ℝ) ≠ 0 := by exact_mod_cast S.det
  funext i
  simp only [inverse_at,DQ.frac,numerator,Nat.cast_mul,denominator_val,Int.cast_mul,
    Int.cast_sum,← mul_div_assoc]
  field_simp
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by field_simp

end Selection

end Signal
end FourTerm
