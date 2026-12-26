module

public import FourTermBound.DVDHScalarInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace ScalarPartner
variable (G : Law d k) (u : Pt k) (g : Orbit n d k)

def weights (i j : Fin d) : ℤ := ∑ t, u t * G.Ω t i j

lemma form_eq (x y : Vec d) :
    ∑ i, ∑ j, (weights G u i j:ℝ)*x i*y j = rowValue u (G.cross x y) := by
  simp only [weights,Int.cast_sum,Int.cast_mul,sum_mul,rowValue,Law.cross,mul_sum]
  rw [sum_comm (f:=fun t i => ∑ j, (u t:ℝ)*((G.Ω t i j:ℝ)*x i*y j))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

def projectedLaw : Law d 1 where
  Ω _ := weights G u
  alternating x _ := by
    rw [form_eq,show G.cross x x = 0 from funext (G.alternating x)]
    simp [rowValue]

lemma projected_cross (x y : Vec d) (j : Fin 1) :
    (projectedLaw G u).cross x y j = rowValue u (G.cross x y) := form_eq G u x y

def character : ScalarPartner n where
  d := d
  W := projectedLaw G u
  X := direction g
  Z y := linearRows (fun _ => u) (principal g y).2
  pure := (Pure.of_principal g).through _

lemma projected_low (h : LowLaw G L) (hk : (k:ℝ) ≤ B) (hu : smallRow u (exp B)) :
    LowLaw (projectedLaw G u) (B+B+L) := by
  intro x y s t hs ht hx hy i
  rw [projected_cross]
  apply (row_cap hu (h x y s t hs ht hx hy) (exp_pos B).le).trans
  simp only [exp_add]
  have he : (k:ℝ) ≤ exp B := by linarith only [hk,add_one_le_exp B]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ exp B*(exp L*s*t))).trans
  exact le_of_eq (by ring)

lemma neg_row (v : Vec k) : rowValue (-u) v = -rowValue u v := by
  simp only [rowValue,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

end ScalarPartner

end DH
end FourTerm
