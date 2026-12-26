module

public import FourTermBound.DVFinite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  {q : ℕ} {c b u v t L : ℝ} {f g : α → ℝ}

def av (f : α → ℝ) := avg univ f

lemma av_const [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c := avg.const univ_nonempty c
lemma av_nonneg (h : ∀ x, 0 ≤ f x) : 0 ≤ av f := avg.nonneg fun _ _ => h _
lemma av_bound [Nonempty α] (h : ∀ x, f x ≤ b) : av f ≤ b :=
  avg.bound univ_nonempty fun _ _ => h _
lemma av_mono (h : ∀ x, f x ≤ g x) : av f ≤ av g := avg.mono fun _ _ => h _
lemma av_congr (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)
lemma av_add (f g : α → ℝ) : av (fun x => f x + g x) = av f + av g := avg.add _ _ _
lemma av_sub (f g : α → ℝ) : av (fun x => f x - g x) = av f - av g := avg.sub _ _ _
lemma av_mul (c : ℝ) (f : α → ℝ) : av (fun x => c * f x) = c * av f := avg.mul _ _ _
lemma av_right (f : α → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c := avg.mul_right _ _ _
lemma av_abs (f : α → ℝ) : |av f| ≤ av (fun x => |f x|) := avg.abs_le_avg _ _
lemma av_swap (F : α → β → ℝ) : av (fun x => av (F x)) = av (fun y => av (fun x => F x y)) :=
  avg.commute _ _ _

lemma av_pair (F : α × β → ℝ) :
    av F = av (fun x => av (fun y => F (x,y))) := by
  simp only [av,avg,card_univ,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,div_eq_mul_inv,← sum_mul,mul_inv]
  ring

lemma av_map {T : α → α} (h : Function.Bijective T) (f : α → ℝ) :
    av (fun x => f (T x)) = av f := by
  rw [av,av,avg,avg,Fintype.sum_bijective T h _ f (fun _ => rfl)]

lemma av_inj {T : α → α} (h : Function.Injective T) (f : α → ℝ) :
    av (fun x => f (T x)) = av f := av_map (Finite.injective_iff_bijective.mp h) f

lemma av_product [DecidableEq ι] (f : ι → α → ℝ) :
    av (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  simp only [av,avg,card_univ,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,
    Fintype.prod_sum (κ:=fun _ : ι => α) f]

lemma av_power (f : α → ℝ) (q : ℕ) :
    (av f)^q = av (fun x : Fin q → α => ∏ i, f (x i)) := by
  rw [av_product (fun _ : Fin q => f),prod_const,card_univ,Fintype.card_fin]

lemma av_squared (f : α → ℝ) :
    (av f)^2 = av (fun x => av (fun y => f x * f y)) := by
  simp only [av_mul,av_right,sq]

end DC
end FourTerm
