module

public import FourTermBound.DVTileDot
public import FourTermBound.DVTilePrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

def Tame (W R : Vec d → ℝ) (b : ℝ) :=
  ∀ u v r, 0 ≤ r → W u ≠ 0 → W v ≠ 0 → Bounded (u-v) r → |R u-R v| ≤ exp b*r

lemma phase_lip (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b) (h : Window W b) (hR : Tame W R b)
    (hr : 0 ≤ r) (hu : Bounded u 10) (hz : Bounded z 10)
    (ha : Bounded (u-v) r) (hc : Bounded (y-z) r) (he : |s-t| ≤ r)
    (hi : W (u-asReal p) ≠ 0) (hj : W (v-asReal p) ≠ 0) :
    |phase R u y s p-phase R v z t p| ≤ exp (3*b)*r := by
  have h1 := abs_le.mp (inner_lip hu hz ha hc hr)
  have h2 := abs_le.mp (index_lip hu (h.supported _ hi) hc hr)
  have h3 := abs_le.mp (hR _ _ _ hr hi hj (by rwa [sub_sub_sub_cancel_right]))
  have h4 := abs_le.mp he
  apply le_trans _ (mul_le_mul_of_nonneg_right (price hb hd) hr)
  rw [abs_le,phase,phase]
  constructor <;> linarith only [h1,h2,h3,h4]

lemma part_lip (P : Pulse) (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b)
    (hr : 0 ≤ r) (hu : Bounded u 10) (hz : Bounded z 10)
    (ha : Bounded (u-v) r) (hc : Bounded (y-z) r) (he : |s-t| ≤ r)
    (hi : W (u-asReal p) ≠ 0) :
    part W R P u y s p - part W R P v z t p ≤ exp (4*b)*r := by
  have hw := h.lip (u-asReal p) (v-asReal p) r hr (by rwa [sub_sub_sub_cancel_right])
  apply le_trans _ (mul_le_mul_of_nonneg_right (allowance hb) hr)
  rw [add_mul]
  by_cases hj : W (v-asReal p) = 0
  · rw [part,part,hj,zero_mul,sub_zero]
    rw [hj,sub_zero] at hw
    exact (mul_le_of_le_one_right (h.cap _).1 (P.cap _).2).trans
      (((le_abs_self _).trans hw).trans (le_add_of_nonneg_right (by positivity)))
  rw [mul_assoc 8]
  exact product_change (P.cap _).1 (P.cap _).2 (h.cap _).1 (h.cap _).2 hw
    ((P.lip _ _).trans (mul_le_mul_of_nonneg_left
      (phase_lip hb hd h hR hr hu hz ha hc he hi hj) (by norm_num)))

lemma read_step (P : Pulse) (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b)
    (hr : 0 ≤ r) (hu : Bounded u 10) (hz : Bounded z 10)
    (ha : Bounded (u-v) r) (hc : Bounded (y-z) r) (he : |s-t| ≤ r) :
    read W R P u y s ≤ exp (4*b)*r + read W R P v z t := by
  apply read_le R P (add_nonneg (by positivity) (read_cap R P h _ _ _).1)
  intro p hi
  exact (sub_le_iff_le_add.mp (part_lip P hb hd h hR hr hu hz ha hc he hi)).trans
    (add_le_add le_rfl (le_read R P h v z t p))

end DG.Tile
end FourTerm
