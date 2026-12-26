module

public import FourTermBound.DVDMSeparate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

variable {v L : ℝ}

/-- Test on the residual divided by v. -/
structure Window (F : Vec d → ℝ) (L : ℝ) : Prop where
  cap : ∀ x, 0 ≤ F x ∧ F x ≤ 1
  stop : ∀ x, F x ≠ 0 → ∀ j, |x j| ≤ 2
  lip : Lip F L

def read (v : ℝ) (c x : Vec d) := arg (x-c) v

lemma read_period (c : Vec d) {x y : Vec d} (h : ∀ i, ∃ j : ℤ, x i - y i = j) :
    read v c x = read v c y := by
  funext i
  obtain ⟨j,hj⟩ := h i
  have he : x i - c i + 1/2 = (y i - c i + 1/2) + j := by linarith only [hj]
  simp only [read,arg,Pi.sub_apply,residual,nearest,he,Int.floor_add_intCast,Int.cast_add]
  congr 1
  linarith only [hj]

variable {F : Vec d → ℝ}

lemma Window.side (h : Window F L) (hv : 0 < v) (hv' : v ≤ 1/100)
    (hl : 1 ≤ L) (c x y : Vec d) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ i, |x i - y i| ≤ r) :
    F (read v c x) - F (read v c y) ≤ L/v*r := by
  by_cases hr' : r ≤ v
  · by_cases hx : F (read v c x) = 0
    · rw [hx]
      exact le_trans (sub_nonpos.mpr (h.cap _).1) (by positivity)
    have hb : block (x-c) (2*v) := by
      intro i
      have hs := h.stop _ hx i
      rwa [read,arg,abs_div,abs_of_pos hv,div_le_iff₀ hv] at hs
    have hn : bounds (x-c) (y-c) r := by
      intro i
      refine ⟨0,?_⟩
      simpa using he i
    apply (le_abs_self _).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    apply h.lip _ _ _ (by positivity)
    intro i
    rw [read,read,arg,arg,← sub_div,abs_div,abs_of_pos hv]
    exact div_le_div_of_nonneg_right (hb.rel hn (by linarith only [hv',hr']) i) hv.le
  have hs : 1 ≤ L/v*r := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le hl ((le_div_iff₀ hv).mpr (by linarith only [hr']))
  exact (sub_le_self _ (h.cap _).1).trans ((h.cap _).2.trans hs)

lemma Window.physical (h : Window F L) (hv : 0 < v) (hv' : v ≤ 1/100)
    (hl : 1 ≤ L) (c : Vec d) : Lip (fun x => F (read v c x)) (L/v) := by
  intro x y r hr he
  exact abs_sub_le_iff.mpr ⟨h.side hv hv' hl c x y r hr he,
    h.side hv hv' hl c y x r hr (by intro i;rw [abs_sub_comm];exact he i)⟩

end DM
end FourTerm
