module

public import FourTermBound.DVDCShiftRegular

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

variable {H L : ℝ} {X Y W : G → ℝ}

def CutAt (R v : ℝ) (f : G → ℝ) : Prop :=
  ∀ X Y : G → ℝ, Capped X 1 → Capped Y 1 →
    av (fun y => av (fun x => X x * Y y * (f (x+y)-R))) ≤ exp (-4*v)

omit [AddCommGroup G] [Fintype G] in
lemma shrink (hw : Capped W (exp v)) : Capped (fun x => exp (-v)*W x) 1 := by
  constructor
  · exact fun x => mul_nonneg (exp_pos _).le (hw.1 x)
  intro x
  apply (mul_le_mul_of_nonneg_left (hw.2 x) (exp_pos (-v)).le).trans
  rw [← exp_add,neg_add_cancel,exp_zero]

lemma cut_line (W f : G → ℝ) (v R z : ℝ) (y : G) :
    av (fun x => exp (-v)*W x*z*(f (x+y)-R)) =
      exp (-v)*z*(step W f y - R*av W) := by
  rw [step,← av_mul,← av_sub,← av_mul]
  exact av_congr fun x => by ring

omit [AddCommGroup G] [Fintype G] in
lemma flag (P : G → Prop) : Capped (bad P) 1 := by
  constructor <;> intro x <;> rw [bad] <;> split <;> norm_num

theorem CutAt.good (hf : CutAt (1+H⁻¹) v f) (hv : 0 ≤ v) : GoodPair H v f := by
  intro W hw
  let P (y : G) := step W f y ≤ (1+H⁻¹)*av W+exp (-v)
  have hu := hf _ _ (shrink hw) (flag P)
  have hx (y : G) : exp (-(2*v))*bad P y ≤
      av (fun x => exp (-v)*W x*bad P y*(f (x+y)-(1+H⁻¹))) := by
    rw [cut_line]
    by_cases h : P y
    · simp [bad,h]
    simp only [bad,h,ite_false,mul_one]
    rw [show -(2*v) = -v+-v by ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold P at h
    linarith only [h]
  have ho := (av_mono hx).trans hu
  rw [av_mul] at ho
  change av (bad P) ≤ exp (-v)
  apply le_of_mul_le_mul_left _ (exp_pos (-(2*v)))
  apply ho.trans
  rw [← exp_add,exp_le_exp]
  linarith only [hv]

end DC
end FourTerm
