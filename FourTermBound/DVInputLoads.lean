module

public import FourTermBound.DVLabel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B T P
namespace DT
variable {x t : ℝ} {a l n p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}
    {R : Blocks n a l} {V : Progressions n} {N : Vec a}

lemma Side.ready {i : Fin n} {b : ℝ} (h : Side x V i b)
    (hx : 100 ≤ x) (hb : exp (5*x) ≤ b) :
    b * exp (-(x^2)) ≤ V.len i := by
  have hp : 0 < b := (exp_pos _).trans_le hb
  have hh := mul_le_mul_of_nonneg_left hb (exp_pos (-x)).le
  rw [← exp_add] at hh
  have hf : exp (-x)*b ≤ 2*(⌊exp (-x)*b⌋₊:ℝ) := by
    linarith only [hh,hx,add_one_le_exp (-x+5*x),Nat.lt_floor_add_one (exp (-x)*b)]
  have h₂ : 2*exp (-(x^2)) ≤ exp (-x)*exp (-x) := by
    apply (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hx,power_step hx (by decide : 1 < 2),pow_one x]
  have he := mul_le_mul_of_nonneg_left h₂ hp.le
  linarith only [he,mul_le_mul_of_nonneg_right hf (exp_pos (-x)).le,h.length]

lemma Slice.pos (h : Slice x t R V N) (i : Fin a) : 0 < N i := (exp_pos _).trans_le (h.size i)

lemma Slice.load (h : Slice x t R V N) (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) (b : Pt a) :
    R.loads V (DJ.squares N) b ≤ exp (x^3) := by
  apply R.load_cap V b (fun i => pow_pos (h.pos i) _) hx ha (j:=2)
  intro i
  have he : 1 ≤ N i := (one_le_exp_iff.mpr (by linarith only [hx])).trans (h.size i)
  exact (h.lin i).ready hx ((h.size i).trans (le_self_pow₀ he (by decide)))

namespace Setup
variable (S : Setup p w U m k)

lemma weight_mul (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (b : ℝ) :
    S.weight i u v b = S.weight i u v 1 * b := by
  simp only [weight]
  split_ifs <;> simp [mul_assoc]

lemma weight_nonneg (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) : 0 ≤ S.weight i u v 1 := by
  have hm : 0 < massFactor (DJ.squares S.M) := factor_pos fun l => pow_pos (S.small.pos l) _
  have hn : 0 < massFactor (DJ.squares S.N) := factor_pos fun l => pow_pos (S.big.pos l) _
  unfold weight
  split_ifs <;> positivity

lemma weight_bound (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (i : Pt I.n) :
    avg S.J.support (fun u => avg S.V.support (fun v => S.weight i u v 1)) ≤
      exp (2*B p^3) := by
  have he := S.count
  have ha := (Nat.cast_le.mpr (by omega : S.a ≤ d)).trans hd
  have hh := (Nat.cast_le.mpr (by omega : S.h ≤ d)).trans hd
  rw [weight_mean S i S.J S.V (fun _ _ => 1)]
  let z := linear S.H (S.beta i)
  let b := linear S.A (S.beta i)
  have ht : S.L.observe S.J (DJ.squares S.M) b (fun _ =>
       S.R.loads S.V (DJ.squares S.N) z) =
      S.L.loads S.J (DJ.squares S.M) b * S.R.loads S.V (DJ.squares S.N) z := by
    rw [show S.L.loads S.J (DJ.squares S.M) b =
      S.L.observe S.J (DJ.squares S.M) b (fun _ => 1) from rfl,
      Blocks.observe,Blocks.observe,mul_assoc,← avg.mul_right]
    congr 1
    apply avg.congr
    intro u _
    split <;> simp
  apply ht.trans_le
  rw [two_mul,exp_add]
  have hn : 0 ≤ S.R.loads S.V (DJ.squares S.N) z :=
    Blocks.observe_nonneg (fun l => pow_pos (S.big.pos l) _) (fun _ _ => zero_le_one)
  exact mul_le_mul (S.small.load hx hh b) (S.big.load hx ha z) hn (exp_pos _).le

end Setup
end DT
end FourTerm
