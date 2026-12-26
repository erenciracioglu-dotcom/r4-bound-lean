module

public import FourTermBound.DVHatVariation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

variable [NeZero q] {v : Code A j q}
variable {u : Vectors A j}

def twisted (A : Chart p w U) (V : Progressions A.total)
    (e : Assign A j q) (b : ℝ) (v : Code A j q) (u : Vectors A j) (s : Face j) (x : Pt I.n) :=
  (anchor A (resolution b) x (v s):ℂ)*phaseSite A (factors A V e b) u s x

omit [NeZero q] in
lemma anchor_norm (v : Mark A q) : ‖(anchor A M x v:ℂ)‖ ≤ 1 := by
  obtain ⟨hl,hr⟩ := anchor_cap (M:=M) A x v
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
  exact hr

omit [NeZero q] in
lemma twist_cost (hb : 100 ≤ b) :
    exp (b^6)*exp (b^33) ≤ exp (b^60) ∧ exp (b^46)+exp (b^35) ≤ exp (b^60) := by
  have h : 1 ≤ b := by linarith
  constructor
  · rw [← exp_add]
    apply exp_monotone
    linarith only [power_step hb (by decide : 33 < 60),pow_le_pow_right₀ h (by decide : 6 ≤ 33),
      one_le_pow₀ h (n:=6)]
  apply (add_le_add le_rfl (exp_monotone (pow_le_pow_right₀ h (by decide : 35 ≤ 46)))).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by
    linarith only [power_step hb (by decide : 46 < 60),le_self_pow₀ h (by decide : (46:ℕ) ≠ 0),hb])

include call in
theorem twist_term (hb : B p ≤ b) (H : DualBounds A b)
    (hW : SmoothWeight A b q W) (hv : v ∈ codes A j q b)
    (hp : (factors A V e b).Priced b) (hu : u ∈ (factors A V e b).indices (b^30))
    (s : Face j) : Twist A (b^60) (twisted A V e b v u s) := by
  have hl := A.big.trans hb
  obtain ⟨Q,hQ,hQ',he⟩ := hp.common (scales V e b) hu
  refine ⟨?_,Or.inr ⟨?_,q*Q,Nat.mul_pos (NeZero.pos q) hQ,?_,?_⟩⟩
  · intro x _
    rw [twisted,norm_mul,phaseSite_norm,mul_one]
    exact anchor_norm _
  · intro x _ ht
    apply active_site call (resolution_low hl) (code_at hv s)
    intro ha
    exact ht (by simp [twisted,ha])
  · rw [Nat.cast_mul]
    exact (mul_le_mul hW.size hQ' (Nat.cast_nonneg _) (exp_pos _).le).trans (twist_cost hl).1
  intro x _ y _ hm h hh hx hy
  apply (unit_product (anchor_norm (v s)) (phaseSite_norm _ _).le).trans
  apply (add_le_add
    (anchor_move call hb _ (coarsen (dvd_mul_right q Q) hm) hh hx hy)
    (site_move call H hl he s (coarsen (dvd_mul_left Q q) hm) hh hy)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (twist_cost hl).2 hh

end LiftLaw
end DN
end FourTerm
