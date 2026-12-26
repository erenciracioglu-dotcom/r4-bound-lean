module

public import FourTermBound.DVTileLaw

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

def phase (R : Vec d → ℝ) (u y : Vec d) (z : ℝ) (p : Pt d) :=
  z + inner u y - 2*inner (asReal p) y + R (u-asReal p)

structure Pulse where
  read : ℝ → ℝ
  cap : ∀ t, 0 ≤ read t ∧ read t ≤ 1
  period : ∀ t (a : ℤ), read (t+a) = read t
  lip : ∀ x y, |read x - read y| ≤ 8*|x-y|

def part (W R : Vec d → ℝ) (P : Pulse) (u y : Vec d) (z : ℝ) (p : Pt d) :=
  W (u-asReal p) * P.read (phase R u y z p)

variable (W R : Vec d → ℝ) (P : Pulse)

lemma add_int (p q : Pt d) : asReal (p+q) = asReal p + asReal q := funext fun _ =>
  Int.cast_add _ _

lemma phase_add (u y : Vec d) (z : ℝ) (p a c : Pt d) (l : ℤ) :
    phase R (u+asReal a) (y+asReal c) (z+l+(inner y (asReal a)-inner u (asReal c))) (p+a) =
      phase R u y z p + ((l - (∑ i, a i*c i) - 2*(∑ i, p i*c i) : ℤ):ℝ) := by
  rw [phase,phase,add_int,add_sub_add_right_eq_sub]
  simp only [inner_add,inner_plus,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    ← inner_int,inner_comm y (asReal a)]
  ring

lemma part_add (u y : Vec d) (z : ℝ) (p a c : Pt d) (l : ℤ) :
    part W R P (u+asReal a) (y+asReal c) (z+l+(inner y (asReal a)-inner u (asReal c))) (p+a) =
      part W R P u y z p := by
  rw [part,part,phase_add,P.period,add_int,add_sub_add_right_eq_sub]

structure Window (W : Vec d → ℝ) (b : ℝ) : Prop where
  cap : ∀ x, 0 ≤ W x ∧ W x ≤ 1
  supported : ∀ x, W x ≠ 0 → Bounded x (exp b)
  lip : ∀ x y r, 0 ≤ r → Bounded (x-y) r → |W x-W y| ≤ exp b*r
  unique : ∀ u p q, W (u-asReal p) ≠ 0 → W (u-asReal q) ≠ 0 → p = q

def active (W : Vec d → ℝ) (u : Vec d) := ∃ p, W (u-asReal p) ≠ 0

def read (W R : Vec d → ℝ) (P : Pulse) (u y : Vec d) (z : ℝ) :=
  if h : active W u then part W R P u y z h.choose else 0

lemma chosen {W : Vec d → ℝ} (h : Window W b) (hp : W (u-asReal p) ≠ 0)
    (y : Vec d) (z : ℝ) : read W R P u y z = part W R P u y z p := by
  have ha : active W u := ⟨p,hp⟩
  rw [read,dite_eq_left ha,h.unique u _ _ ha.choose_spec hp]

lemma read_cap {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (z : ℝ) :
    0 ≤ read W R P u y z ∧ read W R P u y z ≤ 1 := by
  unfold read
  split
  · exact ⟨mul_nonneg (h.cap _).1 (P.cap _).1,
      (mul_le_of_le_one_left (P.cap _).1 (h.cap _).2).trans (P.cap _).2⟩
  norm_num

lemma read_le {W : Vec d → ℝ} (ht : 0 ≤ t)
    (hh : ∀ p, W (u-asReal p) ≠ 0 → part W R P u y s p ≤ t) : read W R P u y s ≤ t := by
  unfold read
  split
  next h => exact hh _ h.choose_spec
  exact ht

lemma le_read {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (s : ℝ) (p : Pt d) :
    part W R P u y s p ≤ read W R P u y s := by
  by_cases hp : W (u-asReal p) = 0
  · rw [part,hp,zero_mul]
    exact (read_cap R P h u y s).1
  exact (chosen R P h hp _ _).symm.le

lemma read_add {W : Vec d → ℝ} (h : Window W b) (u y : Vec d) (z : ℝ) (a c : Pt d) (l : ℤ) :
    read W R P (u+asReal a) (y+asReal c) (z+l+(inner y (asReal a)-inner u (asReal c))) =
      read W R P u y z := by
  apply le_antisymm
  · apply read_le R P (read_cap R P h _ _ _).1
    intro p _
    have ht := part_add W R P u y z (p-a) a c l
    rw [sub_add_cancel] at ht
    rw [ht]
    exact le_read R P h _ _ _ _
  apply read_le R P (read_cap R P h _ _ _).1
  intro p _
  rw [← part_add W R P u y z p a c l]
  exact le_read R P h _ _ _ _

def test {W : Vec d → ℝ} (h : Window W b) : Test (d+d) 1 where
  G := law d
  F x z := read W R P (fst x) (snd x) (z 0)
  cap x z := read_cap R P h _ _ _
  invariant x z a c := by
    change read W R P (fst x + asReal (head a)) (snd x + asReal (tail a))
      (z 0+c 0+(law d).cross x (asReal a) 0) = _
    rw [at_cross]
    exact read_add R P h (fst x) (snd x) (z 0) (head a) (tail a) (c 0)

end DG.Tile
end FourTerm
