module

public import FourTermBound.DVDASkew

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Skew
variable {G : Type} [AddCommGroup G] {A B D : Finset G} {a b c : G → ℂ}
  {x y w z : G} {L t : ℝ}

variable (K : Form G)

lemma projected (B : Finset G) (a b c : G → ℂ) :
    twist K B a b c = ∑ y ∈ B, b y * projection K B a c y := by
  rw [twist,sum_comm]
  simp only [projection,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma square (hd : Domain B D c) (hb : UnitOn B b) (a : G → ℂ) :
    ‖twist K B a b c‖^2 ≤ (B.card:ℝ) * ∑ y ∈ D, ‖projection K B a c y‖^2 := by
  rw [projected]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq B _ _).trans
  apply mul_le_mul _ (sum_le_sum_of_subset_of_nonneg hd.sub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact (sum_le_sum (s:=B) fun x hx => (show ‖b x‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) (hb x hx))).trans_eq
    (by simp)

lemma dual_cap (ha : UnitOn B a) (hc : ∀ x, ‖c x‖ ≤ 1) (z : G) :
    UnitOn B (dual K a c z) := by
  intro x hx
  rw [dual,norm_mul,K.norm,mul_one,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hc _)).trans (ha _ hx)

def row (a c : G → ℂ) (x u y : G) :=
  (a x*c (x+y)*K.F x y) * conj (a u*c (u+y)*K.F u y)

lemma row_eq (a c : G → ℂ) (x u z : G) :
    row K a c x u (z-x-u) =
      dual K a c z x * conj (dual K a c z u) * conj (K.F x (u+u)) := by
  rw [row,dual,dual,show x+(z-x-u)=z-u by abel,show u+(z-x-u)=z-x by abel]
  simp only [map_mul,starRingEnd_self_apply]
  have hh := K.pair x u z
  calc
    _ = (a x*c (z-u))*(conj (a u)*conj (c (z-x)))*
        (K.F x (z-x-u)*conj (K.F u (z-x-u))) := by ring
    _ = _ := by rw [hh]; ring

end DG.Skew
end FourTerm
