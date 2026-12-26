module

public import FourTermBound.DVRational

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
variable {d k : ℕ} {F : Test d k} {x R r : ℝ}


def Test.read (F : Test d k) (g : Vec d × Vec k) := F.F g.1 g.2

lemma Test.read_inv (F : Test d k) (g : Vec d × Vec k) (b : Pt d) (c : Pt k) :
    F.read (F.G.prod g (asReal b,asReal c)) = F.read g := F.invariant _ _ _ _

lemma Test.read_cap (F : Test d k) (g : Vec d × Vec k) : 0 ≤ F.read g ∧ F.read g ≤ 1 :=
  F.cap _ _

lemma Bounded.same {u v : Vec d} (h : Bounded u 1) (he : Bounded (u-v) r) (hr : r ≤ 1) :
    Bounded v 10 := by
  intro i
  have hd := abs_le.mp (he i)
  rw [Pi.sub_apply] at hd
  rw [abs_le]
  constructor <;> linarith only [hd,abs_le.mp (h i),hr]

lemma Data.near_unit (hf : Data F x) {g g' : Vec d × Vec k}
    (hg : Bounded g.1 1) (hh : Bounded g.2 1)
    (hr : 0 ≤ r) (hd : Bounded (g.1-g'.1) r) (hk : Bounded (g.2-g'.2) r) :
    |F.read g - F.read g'| ≤ exp x * r := by
  by_cases ht : r ≤ 1
  · exact hf.lip _ _ _ _ _ hr (fun i => (hg i).trans (by norm_num)) (hg.same hd ht)
      (fun i => (hh i).trans (by norm_num)) (hh.same hk ht) hd hk
  have hb := one_le_exp (by linarith only [hf.large] : 0 ≤ x)
  apply le_trans _ (one_le_mul_of_one_le_of_one_le hb (le_of_not_ge ht))
  rw [abs_le]
  constructor <;> linarith only [F.read_cap g,F.read_cap g']

lemma Data.cross_pair (hf : Data F x) {u v w : Vec d} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hu : Bounded (u-v) r) (hw : Bounded w R) :
    Bounded (F.G.cross u w - F.G.cross v w) (x^2 * exp x * R * r) := by
  intro j
  simp only [Pi.sub_apply,Law.cross,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i l : Fin d) : |(F.G.Ω j i l:ℝ) * u i * w l - F.G.Ω j i l * v i * w l| ≤
      exp x*r*R := by
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hf.coeff j i l) (hu i) (abs_nonneg _) (exp_pos _).le)
      (hw l) (abs_nonneg _) (mul_nonneg (exp_pos _).le hr)
  apply le_trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => he i l))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d) hf.horiz 2)
    (show 0 ≤ exp x*r*R by positivity)
  linarith only [ht]

end FourTerm
