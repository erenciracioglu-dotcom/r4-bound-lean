module

public import FourTermBound.DVDGProfile

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

lemma product_lip {s t : ℝ} {z w z' w' : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w'‖ ≤ 1) (ha : ‖z-z'‖ ≤ s) (hb : ‖w-w'‖ ≤ t) :
    ‖z*w-z'*w'‖ ≤ s+t := by
  rw [show z*w-z'*w'= (z-z')*w'+z*(w-w') by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ha)
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hb)

lemma local_lip (ht : DJ.Mode F b u T) (hg : LowLaw G L) (hb : b ≤ L) (hl : 100 ≤ L)
    (ha : Bounded a 1) (hx : Bounded x 2) (hy : Bounded y 2)
    (hr : 0 ≤ r) (hc : Bounded (x-y) r) :
    ‖kernel G T a x - kernel G T a y‖ ≤ exp (2*L)*r := by
  have had (x : Vec d) (h : Bounded x 2) : Bounded (x+a) 3 := fun i =>
    (abs_add_le _ _).trans ((add_le_add (h i) (ha i)).trans (by norm_num))
  have h₁ := ht.lip (x+a) (y+a) r hr (had x hx) (had y hy)
    (by rw [add_sub_add_right_eq_sub];exact hc)
  have h₂ := ht.lip x y r hr (fun i => (hx i).trans (by norm_num))
    (fun i => (hy i).trans (by norm_num)) hc
  have h₃ : ‖wave (skew G a x) - wave (skew G a y)‖ ≤ 8*(exp L*r) := by
    apply (wave.variation _ _).trans
    rw [← map_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [mul_one,skew_at] using hg a (x-y) 1 r zero_le_one hr ha hc 0
  have h₄ : ‖T (x+a)*conj (T x)‖ ≤ 1 := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.cap _)).trans (ht.cap _)
  apply (product_lip h₄ (wave.norm _).le (product_lip (t:=exp b*r) (ht.cap _)
    (by rw [RCLike.norm_conj];exact ht.cap _) h₁
    (by rw [← map_sub,RCLike.norm_conj];exact h₂)) h₃).trans
  have he : 10 * exp L ≤ exp (2*L) := by
    rw [two_mul,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,add_one_le_exp L]) (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right he hr,mul_le_mul_of_nonneg_right (exp_monotone hb) hr]

theorem variation (ht : DJ.Mode F b u T) (hg : LowLaw G L) (hw : Covariant G T)
    (hb : b ≤ L) (hl : 100 ≤ L) (ha : Bounded a 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : Bounded (x-y) r) :
    ‖kernel G T a x - kernel G T a y‖ ≤ exp (2*L)*r := by
  obtain ⟨p,hp⟩ := floor_reduce y
  rw [← period hw a x p,← period hw a y p]
  apply local_lip ht hg hb hl ha _ (fun i => (hp i).trans (by norm_num)) hr
  · rw [add_sub_add_right_eq_sub]
    exact hc
  intro i
  have he := abs_le.mp (hc i)
  have hu := abs_le.mp (hp i)
  simp only [Pi.add_apply,Pi.sub_apply] at he hu ⊢
  rw [abs_le]
  constructor <;> linarith only [he,hu,hr']

end DG.Profile
end FourTerm
