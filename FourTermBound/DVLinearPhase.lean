module

public import FourTermBound.DVDISlice
public import FourTermBound.DVGeometric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

def Strong (J : Box) (L : ℝ) (f : Pt J.n → ℝ) : Prop :=
  ∃ V, DI.Slice L J V ∧ exp (-L) ≤ ‖cavg V.support (fun x => wave (f x))‖

lemma difference (V : Progressions n) (c : ℝ) (a : Vec n) (i : Fin n) (x : Pt n) :
    form c a (V.point (x+axis i)) = (V.step:ℝ)*a i + form c a (V.point x) := by
  simp only [form,Progressions.point,Pi.add_apply,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    mul_add,sum_add_distrib]
  simp [axis,Pi.single_apply,mul_ite]
  ring

lemma small_residual (V : Progressions J.n) (c : ℝ) (a : Vec J.n) (i : Fin J.n) :
    ‖cavg V.support (fun x => wave (form c a x))‖ * |residual (V.step*a i)| ≤ 1/(V.len i:ℝ) := by
  rw [V.average]
  apply geometric (I:=V.box)
  · intro x
    exact (wave.norm _).le
  intro x
  rw [difference,wave.add]

lemma normalized {u M t : ℝ} (hM : 0 < M)
    (hm : t*exp (-L) ≤ M) (hu : exp (-L)*|u| ≤ 1/M) :
    |u| * t ≤ exp (2*L) := by
  have he := (mul_le_mul_of_nonneg_left hm (mul_nonneg (exp_pos _).le (abs_nonneg u))).trans
    ((le_div_iff₀ hM).mp hu)
  rw [show exp (-L)*|u| * (t*exp (-L)) = |u| * t*(exp (-L)*exp (-L)) by ring,← exp_add,
    show -L+ -L = -(2*L) by ring,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at he
  exact he

lemma precision (hv : DI.Slice L J V)
    (hh : exp (-L) ≤ ‖cavg V.support (fun x => wave (form c a x))‖) (i : Fin J.n) :
    |a i - (nearest (V.step*a i):ℝ)/V.step| * J.H i ≤ exp (2*L) := by
  have hp : 1 ≤ (V.step:ℝ) := by exact_mod_cast V.positive
  have he : a i - (nearest (V.step*a i):ℝ)/V.step =
      residual (V.step*a i)/(V.step:ℝ) := by
    rw [residual,sub_div,mul_div_cancel_left₀ _ (by positivity)]
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) V.step)]
  apply (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hp) (Nat.cast_nonneg _)).trans
  exact normalized (by exact_mod_cast V.nonempty i) (hv.length i)
    ((mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans (small_residual _ _ _ _))

end Phase
end FourTerm
