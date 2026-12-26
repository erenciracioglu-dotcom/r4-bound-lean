module

public import FourTermBound.DVGroup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {d k : ℕ} {B ε A : ℝ} {F : Test d k}

lemma bounded_mono {x : Vec d} (h : Bounded x A) (he : A ≤ B) : Bounded x B :=
  fun i => (h i).trans he

lemma bounded_shift {x y : Vec d} (h : Bounded x A) (g : Bounded (x-y) B) :
    Bounded y (A+B) := by
  intro i
  have h₁ := abs_le.mp (h i)
  have h₂ := abs_le.mp (g i)
  rw [Pi.sub_apply] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma sum_bound {f : Fin d → ℝ} (h : ∀ i, |f i| ≤ A) :
    |∑ i, f i| ≤ d*A := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

lemma Data.cross_estimate (h : Data F B) (x y b : Vec d) (he : 0 ≤ ε)
    (hh : Bounded (x-y) ε) (hb : Bounded b A) (j : Fin k) :
    |F.G.cross x b j - F.G.cross y b j| ≤ d*(d*(exp B*ε*A)) := by
  simp only [Law.cross,← sum_sub_distrib]
  apply sum_bound
  intro i
  apply sum_bound
  intro l
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (h.coeff j i l) (hh i) (abs_nonneg _) (exp_pos _).le)
    (hb l) (abs_nonneg _) (mul_nonneg (exp_pos _).le he)

lemma Data.reduced_distance (h : Data F B) {x y : Vec d} {z w : Vec k} {r : ℝ}
    (hr : 0 ≤ r) (hx : Bounded x 1) (hz : Bounded z 1)
    (hx' : Bounded (x-y) r) (hz' : Bounded (z-w) r) :
    |F.F x z - F.F y w| ≤ exp B * r := by
  rcases le_total r 1 with hs|hs
  · exact h.lip _ _ _ _ _ hr (bounded_mono hx (by norm_num))
      (bounded_mono (bounded_shift hx hx') (by linarith))
      (bounded_mono hz (by norm_num)) (bounded_mono (bounded_shift hz hz') (by linarith)) hx' hz'
  · apply le_trans _ (one_le_mul_of_one_le_of_one_le (one_le_exp
      (by linarith only [h.large] : 0 ≤ B)) hs)
    rw [abs_le]
    constructor <;> linarith only [(F.cap x z).1,(F.cap x z).2,(F.cap y w).1,(F.cap y w).2]

def horizontalCost (d : ℕ) (B A ε : ℝ) :=
  exp B * (ε + d*(d*(exp B*ε*(A+1))))

/-- The original central argument can be arbitrary. Both points use the same
integral right translation, chosen to reduce the point at x. -/
theorem Data.horizontal (h : Data F B) (x y : Vec d) (z : Vec k)
    (ha : 0 ≤ A) (he : 0 ≤ ε) (hx : Bounded x A) (hxy : Bounded (x-y) ε) :
    |F.F x z - F.F y z| ≤ horizontalCost d B A ε := by
  obtain ⟨b,hb⟩ := floor_reduce x
  have hb' : Bounded (asReal b) (A+1) := by
    intro i
    have h₁ := abs_le.mp (hb i)
    rw [Pi.add_apply] at h₁
    rw [abs_le]
    constructor <;> linarith only [h₁, abs_le.mp (hx i)]
  obtain ⟨c,hc⟩ := floor_reduce (z+F.G.cross x (asReal b))
  rw [add_right_comm] at hc
  rw [← F.invariant x z b c, ← F.invariant y z b c, horizontalCost]
  apply h.reduced_distance (by positivity) hb hc
  · rw [add_sub_add_right_eq_sub]
    exact bounded_mono hxy (le_add_of_nonneg_right (by positivity))
  · rw [add_sub_add_left_eq_sub]
    intro i
    exact (h.cross_estimate _ _ _ he hxy hb' i).trans (le_add_of_nonneg_left he)

end FourTerm
