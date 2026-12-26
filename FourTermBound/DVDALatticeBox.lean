module

public import FourTermBound.DVDDParity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

def defect (θ : Fin d → ℝ) (p : Pt (d+1)) (i : Fin d) :=
  (p 0:ℝ)*θ i - p i.succ

def Fits (q : ℕ) (θ : Fin d → ℝ) (w : ℝ) (p : Pt (d+1)) (r : ℝ) :=
  |(p 0:ℝ)| ≤ r*q ∧ ∀ i, |defect θ p i| ≤ r*w

lemma fits_sub (hp : Fits q θ w p r) (hp' : Fits q θ w p' s) :
    Fits q θ w (p-p') (r+s) := by
  constructor
  · rw [Pi.sub_apply,Int.cast_sub,add_mul]
    exact (abs_sub _ _).trans (add_le_add hp.1 hp'.1)
  intro i
  rw [add_mul,show defect θ (p-p') i = defect θ p i-defect θ p' i by
    simp only [defect,Pi.sub_apply,Int.cast_sub]
    ring]
  exact (abs_sub _ _).trans (add_le_add (hp.2 i) (hp'.2 i))

lemma halves (q : ℕ) (θ : Fin d → ℝ) (w : ℝ) : Halves (Fits q θ w) := by
  intro x s hs
  constructor
  · have ht := hs.1
    rw [Pi.add_apply,Int.cast_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith only [ht]
  intro i
  have ht := hs.2 i
  rw [show defect θ (x+x) i = 2*defect θ x i by
    simp only [defect,Pi.add_apply,Int.cast_add]
    ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  linarith only [ht]

lemma small_int {z : ℤ} (hz : |(z:ℝ)| < 1) : z = 0 := by
  have hh : |z| < (1:ℤ) := by exact_mod_cast hz
  have := abs_lt.mp hh
  omega

lemma unique (hw : w ≤ 1) (hs : 0 ≤ s) (hr : s < 1) (hp : Fits q θ w p s)
    (hz : p 0 = 0) : p = 0 := by
  ext i
  cases i using Fin.cases
  · exact hz
  rename_i j
  have ht := hp.2 j
  rw [defect,hz,Int.cast_zero,zero_mul,zero_sub,abs_neg] at ht
  exact small_int (ht.trans_lt ((mul_le_of_le_one_right hs hw).trans_lt hr))

lemma discrete (hq : 1 ≤ (q:ℝ)) (θ : Fin d → ℝ) (hw : w ≤ 1) :
    Discrete (Fits q θ w) (1/q) := by
  intro p s hs hp
  have hq' : 0 < (q:ℝ) := zero_lt_one.trans_le hq
  have hn : 0 ≤ s := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hp.1) hq'
  exact unique hw hn (hs.trans_le (one_div_le_one_div_of_le zero_lt_one hq |>.trans
    (by norm_num))) hp (small_int (hp.1.trans_lt ((lt_div_iff₀ hq').mp hs)))

end DA.Lattice
end FourTerm
