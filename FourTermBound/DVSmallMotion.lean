module

public import FourTermBound.DVModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {u : Pt k} {T : Vec d → ℂ} {ε : ℝ}

def omega (F : Test d k) (u : Pt k) (x y : Vec d) := rowValue u (F.G.cross x y)

lemma omega_add (F : Test d k) (u : Pt k) (x y z : Vec d) :
    omega F u (x+y) z = omega F u x z + omega F u y z := by
  simp only [omega,rowValue,Law.cross,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma omega_right (F : Test d k) (u : Pt k) (x y z : Vec d) :
    omega F u x (y+z) = omega F u x y + omega F u x z := by
  simp only [omega,rowValue,Law.cross,Pi.add_apply,mul_add,sum_add_distrib]

def motionCost (b ε : ℝ) (d k : ℕ) :=
  exp b * ε + 8*(k*(exp (b^5)*(d*(d*(exp b*ε*1)))))

lemma Mode.return_chart (ht : Mode F b u T) (x : Vec d) (p : Pt d) :
    T x = T (x+asReal p)*wave (omega F u x (asReal p)) := by
  rw [ht.law,mul_assoc,← wave.add,omega,neg_add_cancel,wave.zero,mul_one]

lemma Mode.motion (ht : Mode F b u T) (h : Data F b)
    (hε : 0 ≤ ε) (he : ε ≤ 1) {ρ : Vec d} (hρ : Bounded ρ ε) (x : Vec d) :
    ‖T (x+ρ) - T x * wave (-omega F u ρ x)‖ ≤ motionCost b ε d k := by
  obtain ⟨p,hp⟩ := floor_reduce x
  have hx : Bounded (x+ρ+asReal p) 3 := by
    rw [add_right_comm]
    intro i
    rw [Pi.add_apply]
    apply (abs_add_le _ _).trans
    linarith only [hp i,hρ i,he]
  have hd : Bounded (x+ρ+asReal p-(x+asReal p)) ε := by
    rw [add_sub_add_right_eq_sub,add_sub_cancel_left]
    exact hρ
  have hw : |omega F u ρ (x+asReal p)| ≤ k*(exp (b^5)*(d*(d*(exp b*ε*1)))) := by
    apply sum_bound
    intro i
    rw [abs_mul]
    apply mul_le_mul (ht.small i) _ (abs_nonneg _) (exp_pos _).le
    have hs := h.cross_estimate ρ 0 (x+asReal p) hε (by simpa using hρ) hp i
    simpa [Law.cross] using hs
  rw [ht.return_chart (x+ρ) p,ht.return_chart x p,mul_assoc,← wave.add]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (T (x+asReal p) * wave (omega F u (x+ρ) (asReal p))) _).trans
  apply add_le_add
  · rw [← sub_mul,norm_mul,wave.norm,mul_one]
    exact ht.lip _ _ _ hε hx (bounded_mono hp (by norm_num)) hd
  · rw [← mul_sub,norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (ht.cap _))
    apply (wave.variation _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 8)
    rw [omega_right] at hw
    rw [omega_add]
    convert hw using 2
    ring

lemma Mode.full_motion (ht : Mode F b u T) (h : Data F b)
    (hε : 0 ≤ ε) (he : ε ≤ 1) {ρ : Vec d} (hρ : Bounded ρ ε)
    (x : Vec d) (p : Pt d) :
    ‖T (x+ρ+asReal p) - T x *
      wave (-omega F u ρ x + -omega F u (x+ρ) (asReal p))‖ ≤ motionCost b ε d k := by
  rw [ht.law,wave.add,← mul_assoc]
  unfold omega
  rw [← sub_mul,norm_mul,wave.norm,mul_one]
  exact ht.motion h hε he hρ x

end DJ
end FourTerm
