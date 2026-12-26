module

public import FourTermBound.DVDAPairBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open scoped ComplexConjugate
open Skew
variable {W : Padded I → ℝ} {h ξ : Padded I} {a₁ a₂ : Pt d → ℂ}
  {R : Matrix (Fin d) (Fin I.n) ℤ}

/-- The last accounting step of the inverse estimate with the rank and the
density kept as they are. -/
lemma sharp_out {a u v κ ρ : ℝ} (hd : (d:ℝ) ≤ ρ) (hv0 : 0 ≤ v)
    (hu : exp (-κ)*a ≤ u) (hv : exp (-(b^44))^3*u ≤ ((3:ℝ)^d)^3*v) :
    exp (-(κ + 3*b^44 + 9*ρ))*a ≤ v := by
  have ht : ((3:ℝ)^d)^3 ≤ exp (9*ρ) := by
    have h3 : (3:ℝ)^d ≤ exp ((d:ℝ)*3) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 3]) _
    have h9 : (exp ((d:ℝ)*3))^3 = exp (9*(d:ℝ)) := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    exact ((pow_le_pow_left₀ (by positivity) h3 3).trans_eq h9).trans
      (exp_monotone (by linarith only [hd]))
  have h1 : exp (-(b^44))^3 = exp (-(3*b^44)) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : exp (-(3*b^44))*(exp (-κ)*a) ≤ exp (9*ρ)*v := by
    rw [← h1]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (hv.trans (mul_le_mul_of_nonneg_right ht hv0))
  have h3 : exp (-(κ + 3*b^44 + 9*ρ))*a =
      exp (-(9*ρ))*(exp (-(3*b^44))*(exp (-κ)*a)) := by
    rw [show -(κ + 3*b^44 + 9*ρ) = -(9*ρ) + (-(3*b^44) + -κ) by ring,exp_add,exp_add]
    ring
  rw [h3]
  apply (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem Strong.mixed_sharp (hs : Strong I V M b) (hw : ∀ x, |W x| ≤ 1)
    (m : Bilin (Pt d)) (ha : UnitOn (box M 1) a₁) (hb : UnitOn (box M 1) a₂)
    (hh : exp (-(b^44))*((box M 1).card:ℝ)^2 ≤
      ‖mixed m (box M 1) a₁ a₂ (restricted I V M h W)‖)
    {ρ κ : ℝ} (hρ : (d:ℝ) ≤ ρ)
    (hκ : exp (-κ)*Fintype.card (Padded I) ≤ (box M 1).card) :
    ∃ (c : Pt I.n) (Q : _root_.FourTerm.Quad d),
      exp (-(κ + 3*b^44 + 9*ρ))*Fintype.card (Padded I) ≤
        ‖total I V (twice M) c Q W‖ := by
  obtain ⟨ξ,hξ⟩ := Progression.extract (pairing I) m
    (hs.proper.mono (box_mono (by norm_num))) ha hb (restricted_cap hw)
    (fun _ hx => restricted_mem hx) (exp_pos _).le hh
  obtain ⟨c,Q,he⟩ := readout V M h ξ W m
  rw [he] at hξ
  exact ⟨c,Q,sharp_out hρ (norm_nonneg _) hκ hξ⟩

open Derivatives
variable {p₀ : Padded I × Padded I} {z : Padded I} {η : Pt d → ℂ}

open Model
open scoped Pointwise
attribute [local instance 2100] classicalPad

variable {A : Finset (Padded I × Padded I)}

theorem Strong.joint_sharp (hs : Strong I V M b) (hw : ∀ x, |W x| ≤ 1)
    (hc : Core (pairing I) (fun x => W x) (b^40) A)
    (hp : ∀ w ∈ box M 1, joint I V R w ∈ 2 • A - 2 • A)
    {ρ κ : ℝ} (hρ : (d:ℝ) ≤ ρ)
    (hκ : exp (-κ)*Fintype.card (Padded I) ≤ (box M 1).card) :
    ∃ (c : Pt I.n) (Q : _root_.FourTerm.Quad d),
      exp (-(κ + 3*b^44 + 9*ρ))*Fintype.card (Padded I) ≤
        ‖total I V (twice M) c Q W‖ := by
  obtain ⟨p₀,hh⟩ := hc.displace hp
  have hf (x) : ‖(W x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hw x
  obtain ⟨η,hη,z,hz⟩ := pick (pairing I) hf (direction I V) hh
  rw [diagonal] at hz
  exact hs.mixed_sharp hw (crossForm I V R) (first_cap hw) (second_cap hη)
    ((mul_le_mul_of_nonneg_right (shift_cost hs.large) (sq_nonneg _)).trans hz) hρ hκ

end DG.Progression
end FourTerm
