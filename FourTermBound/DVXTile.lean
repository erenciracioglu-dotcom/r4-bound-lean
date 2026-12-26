module

public import FourTermBound.DVTileData
public import FourTermBound.DVTileOrbit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t K : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

/-- A pulse with a free Lipschitz constant `K`: a function of period one
with values in `[0,1]`. The pulses of `Pulse` have the constant 8. -/
structure Wide (K : ℝ) where
  read : ℝ → ℝ
  cap : ∀ t, 0 ≤ read t ∧ read t ≤ 1
  period : ∀ t (a : ℤ), read (t+a) = read t
  lip : ∀ x y, |read x - read y| ≤ K*|x-y|

def wpart (W R : Vec d → ℝ) (P : Wide K) (u y : Vec d) (z : ℝ) (p : Pt d) :=
  W (u-asReal p) * P.read (phase R u y z p)

def wread (W R : Vec d → ℝ) (P : Wide K) (u y : Vec d) (z : ℝ) :=
  if h : active W u then wpart W R P u y z h.choose else 0

section
variable (W R : Vec d → ℝ) (P : Wide K)

lemma wpart_add (u y : Vec d) (z : ℝ) (p a c : Pt d) (l : ℤ) :
    wpart W R P (u+asReal a) (y+asReal c) (z+l+(inner y (asReal a)-inner u (asReal c))) (p+a) =
      wpart W R P u y z p := by
  rw [wpart,wpart,phase_add,P.period,add_int,add_sub_add_right_eq_sub]

lemma wchosen {W : Vec d → ℝ} (h : Window W b) (hp : W (u-asReal p) ≠ 0)
    (y : Vec d) (z : ℝ) : wread W R P u y z = wpart W R P u y z p := by
  have ha : active W u := ⟨p,hp⟩
  rw [wread,dite_eq_left ha,h.unique u _ _ ha.choose_spec hp]

lemma wread_cap {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (z : ℝ) :
    0 ≤ wread W R P u y z ∧ wread W R P u y z ≤ 1 := by
  unfold wread
  split
  · exact ⟨mul_nonneg (h.cap _).1 (P.cap _).1,
      (mul_le_of_le_one_left (P.cap _).1 (h.cap _).2).trans (P.cap _).2⟩
  norm_num

lemma wread_le {W : Vec d → ℝ} (ht : 0 ≤ t)
    (hh : ∀ p, W (u-asReal p) ≠ 0 → wpart W R P u y s p ≤ t) : wread W R P u y s ≤ t := by
  unfold wread
  split
  next h => exact hh _ h.choose_spec
  exact ht

lemma wle_read {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (s : ℝ) (p : Pt d) :
    wpart W R P u y s p ≤ wread W R P u y s := by
  by_cases hp : W (u-asReal p) = 0
  · rw [wpart,hp,zero_mul]
    exact (wread_cap R P h u y s).1
  exact (wchosen R P h hp _ _).symm.le

lemma wread_add {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (z : ℝ) (a c : Pt d) (l : ℤ) :
    wread W R P (u+asReal a) (y+asReal c) (z+l+(inner y (asReal a)-inner u (asReal c))) =
      wread W R P u y z := by
  apply le_antisymm
  · apply wread_le R P (wread_cap R P h _ _ _).1
    intro p _
    have ht := wpart_add W R P u y z (p-a) a c l
    rw [sub_add_cancel] at ht
    rw [ht]
    exact wle_read R P h _ _ _ _
  apply wread_le R P (wread_cap R P h _ _ _).1
  intro p _
  rw [← wpart_add W R P u y z p a c l]
  exact wle_read R P h _ _ _ _

/-- The test of a window, a correction and a wide pulse. -/
def wtest {W : Vec d → ℝ} (h : Window W b) : Test (d+d) 1 where
  G := law d
  F x z := wread W R P (fst x) (snd x) (z 0)
  cap x z := wread_cap R P h _ _ _
  invariant x z a c := by
    change wread W R P (fst x + asReal (head a)) (snd x + asReal (tail a))
      (z 0+c 0+(law d).cross x (asReal a) 0) = _
    rw [at_cross]
    exact wread_add R P h (fst x) (snd x) (z 0) (head a) (tail a) (c 0)

end

section
variable {W R : Vec d → ℝ}

lemma wpart_lip (P : Wide K) (hK : 0 ≤ K) (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b)
    (hr : 0 ≤ r) (hu : Bounded u 10) (hz : Bounded z 10)
    (ha : Bounded (u-v) r) (hc : Bounded (y-z) r) (he : |s-t| ≤ r)
    (hi : W (u-asReal p) ≠ 0) :
    wpart W R P u y s p - wpart W R P v z t p ≤ (exp b + K*exp (3*b))*r := by
  have hw := h.lip (u-asReal p) (v-asReal p) r hr (by rwa [sub_sub_sub_cancel_right])
  rw [add_mul]
  by_cases hj : W (v-asReal p) = 0
  · rw [wpart,wpart,hj,zero_mul,sub_zero]
    rw [hj,sub_zero] at hw
    exact (mul_le_of_le_one_right (h.cap _).1 (P.cap _).2).trans
      (((le_abs_self _).trans hw).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hK (exp_pos _).le) hr)))
  rw [mul_assoc K]
  exact product_change (P.cap _).1 (P.cap _).2 (h.cap _).1 (h.cap _).2 hw
    ((P.lip _ _).trans (mul_le_mul_of_nonneg_left
      (phase_lip hb hd h hR hr hu hz ha hc he hi hj) hK))

lemma wread_step (P : Wide K) (hK : 0 ≤ K) (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b)
    (hr : 0 ≤ r) (hu : Bounded u 10) (hz : Bounded z 10)
    (ha : Bounded (u-v) r) (hc : Bounded (y-z) r) (he : |s-t| ≤ r) :
    wread W R P u y s ≤ (exp b + K*exp (3*b))*r + wread W R P v z t := by
  apply wread_le R P (add_nonneg (mul_nonneg (add_nonneg (exp_pos _).le
    (mul_nonneg hK (exp_pos _).le)) hr) (wread_cap R P h _ _ _).1)
  intro p hi
  exact (sub_le_iff_le_add.mp (wpart_lip P hK hb hd h hR hr hu hz ha hc he hi)).trans
    (add_le_add le_rfl (wle_read R P h v z t p))

lemma wallowance {κ : ℝ} (hb : 100 ≤ b) (hκ : 0 ≤ κ) (hKκ : K ≤ exp κ) :
    exp b + K*exp (3*b) ≤ exp (4*b+κ) := by
  have h8 := allowance hb
  have he1 : 1 ≤ exp κ := one_le_exp hκ
  have hK3 : K*exp (3*b) ≤ exp κ * exp (3*b) := mul_le_mul_of_nonneg_right hKκ (exp_pos _).le
  have h9 := mul_le_mul_of_nonneg_right h8 (exp_pos κ).le
  have h10 : exp b ≤ exp b * exp κ := le_mul_of_one_le_right (exp_pos _).le he1
  have h11 : 0 ≤ exp (3*b) * exp κ := by positivity
  rw [exp_add]
  linarith only [h9,h10,hK3,h11]

/-- The data of the test of a wide pulse: the bound grows by the logarithm
of the Lipschitz constant of the pulse. -/
theorem wdata (P : Wide K) (hK : 0 ≤ K) {κ : ℝ} (hκ : 0 ≤ κ) (hKκ : K ≤ exp κ)
    (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b)
    (h : Window W b) (hR : Tame W R b) : Data (wtest R P h) (4*b+κ) where
  large := by linarith
  horiz := by push_cast; linarith
  central := by norm_num; linarith
  coeff i j l := (law_size i j l).trans (one_le_exp (by linarith))
  lip x x' a a' r hr hx hx' _ _ hxx haa := by
    have hm := mul_le_mul_of_nonneg_right (wallowance hb hκ hKκ) hr
    have h1 := wread_step P hK hb hd h hR hr
      (u:=fst x) (v:=fst x') (y:=snd x) (z:=snd x') (s:=a 0) (t:=a' 0)
      (fun i => hx _) (fun i => hx' _) (fun i => hxx _) (fun i => hxx _) (haa 0)
    have h2 := wread_step P hK hb hd h hR hr
      (u:=fst x') (v:=fst x) (y:=snd x') (z:=snd x) (s:=a' 0) (t:=a 0)
      (fun i => hx' _) (fun i => hx _) (fun i => reverse hxx _)
      (fun i => reverse hxx _) (reverse haa 0)
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (h1.trans (add_le_add hm le_rfl)),
      sub_le_iff_le_add.mpr (h2.trans (add_le_add hm le_rfl))⟩

variable (Q : Quad d)
variable {U : Pt m → Vec d} (ha : ∀ i, Affine (fun x => U x i))

lemma wevaluate (P : Wide K) (h : Window W b) (x : Pt m) :
    (orbit Q ha).test (wtest (corr Q) P h) x =
      wread W (corr Q) P (U x) (slope Q (U x)) (center Q (U x)) := by
  have hx (u v : Vec d) : fst (Fin.append u v) = u := funext fun i => Fin.append_left _ _ i
  have hy (u v : Vec d) : snd (Fin.append u v) = v := funext fun i => Fin.append_right _ _ i
  simp only [Orbit.test,wtest,orbit,hx,hy]

/-- On the index where the window is not zero, the test of a wide pulse is
the window times the pulse read at the quadratic polynomial. -/
lemma wat_index (P : Wide K) (h : Window W b) (x : Pt m)
    (hp : W (U x-asReal p) ≠ 0) :
    (orbit Q ha).test (wtest (corr Q) P h) x =
      W (U x-asReal p) * P.read (Q.eval p) := by
  rw [wevaluate,wchosen _ _ h hp,wpart,on_phase,integral,P.period]

lemma woutside (P : Wide K) (h : Window W b) (x : Pt m)
    (hp : ∀ p, W (U x-asReal p) = 0) :
    (orbit Q ha).test (wtest (corr Q) P h) x = 0 := by
  rw [wevaluate,wread,dite_eq_right]
  exact fun ⟨p,hh⟩ => hh (hp p)

end

end DG.Tile
end FourTerm
