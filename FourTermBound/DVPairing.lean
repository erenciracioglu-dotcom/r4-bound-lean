module

public import FourTermBound.DVPermute
public import FourTermBound.DVOrtho

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

def pairing (x y : Pt m) := ∑ i, x i * y i
def column (J : Fin n → Pt m) (i : Fin m) : Pt n := fun l => J l i

lemma pairing_comm (x y : Pt m) : pairing x y = pairing y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma pairing_add (x y z : Pt m) : pairing (x+y) z = pairing x z + pairing y z := by
  simp only [pairing,Pi.add_apply,add_mul,sum_add_distrib]

lemma pairing_sub (x y z : Pt m) : pairing (x-y) z = pairing x z - pairing y z := by
  simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma pairing_times (g : ℕ) (x y : Pt m) : pairing (times g x) y = g * pairing x y := by
  simp only [pairing,times,mul_assoc,mul_sum]

lemma pairing_mod {x y : Pt m} (h : Matches q x y) (z : Pt m) :
    (q:ℤ) ∣ pairing x z - pairing y z := by
  rw [← pairing_sub]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

lemma pairing_column (J : Fin n → Pt m) (x : Pt m) (b : Pt n) :
    pairing (linear J x) b = pairing (fun i => pairing (column J i) b) x := by
  simp only [linear,pairing,column,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

def phase (q : ℕ) (x : ℤ) := wave ((x:ℝ)/q)

lemma phase_one (hq : 0 < q) {x : ℤ} (hd : (q:ℤ) ∣ x) : phase q x = 1 := by
  obtain ⟨y,rfl⟩ := hd
  rw [phase,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ (by positivity),wave.integer]

lemma phase_mod (hq : 0 < q) {x y : ℤ} (h : (q:ℤ) ∣ x-y) :
    phase q x = phase q y := by
  have hh := phase_one hq h
  rw [← sub_add_cancel x y,phase,Int.cast_add,add_div,wave.add,← phase,hh,one_mul]
  rfl

lemma phase_sum (hq : 0 < q) (x : Pt m) :
    (∑ i ∈ cube m q, phase q (pairing x i)) =
      if Matches q x 0 then ((q^m:ℕ):ℂ) else 0 := by
  let M : Fin m → ℕ := fun _ => q
  have he : Matches q x 0 ↔ rems q x = 0 := by
    rw [matches_iff]
    rw [show rems q (0:Pt m) = 0 by ext; simp [rems]]
  have hh := DJ.orthogonal (M:=M) (u:=rems q x) (fun _ => hq)
    (fun i => by
      obtain ⟨hi,hj⟩ := cube_mem.mp (rems_mem hq x) i
      rw [abs_of_nonneg hi]; exact hj)
  rw [he,← show (∏ i, M i) = q^m by simp [M]]
  refine Eq.trans ?_ (hh.trans ?_)
  case refine_2 => by_cases h : rems q x = 0 <;> simp [h]
  refine sum_congr (by rfl) fun i _ => ?_
  apply (phase_mod hq (pairing_mod (match_rems q x).symm i)).trans
  simp only [phase,pairing,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,rowValue,DJ.freq,M,sum_mul,mul_assoc]

end CY
end FourTerm
