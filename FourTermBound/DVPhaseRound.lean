module

public import FourTermBound.DVPhaseSeveral
public import FourTermBound.DVRealCoefficients

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace Phase
variable {n k m d q : ℕ} {J : Box} {V : Progressions J.n} {b c L r : ℝ}
  {f : Pt J.n → ℝ} {a : Vec J.n} {i : Fin J.n}

variable {g : Fin m → Pt J.n → ℝ} (P : ∀ j, Parts J L (g j))

open Signal.Selection
variable (S : DK.Frame m)

def integerPart := (floor_reduce (inverse S (constant g))).choose

def slowLift (x : Pt J.n) := inverse S (smooth P x) + asReal (integerPart (g:=g) S)
def fastLift (x : Pt J.n) := inverse S (rational P x)
def denom := denominator S * commonQ P
def num (x : Pt J.n) := numerator S (terms P x)

lemma at_denominator (x : Pt J.n) :
    fastLift P S x = DQ.frac (denom P S) (num P S x) :=
  fraction S (terms P x) _ (common_pos P)

lemma positive : 0 < denom P S := Nat.mul_pos (denominator_pos S) (common_pos P)

lemma num_mod {x y : Pt J.n} (h : Smoothing.Matches q x y) :
    Smoothing.Matches q (num P S x) (num P S y) :=
  numerator_mod S (respects _ h)

lemma slow_affine : Coordinates (slowLift P S) := by
  have he : Coordinates (error P) := fun j => (P j).aff
  exact (((Coordinates.const (constant g)).add he).through (inverse S)).add
    (Coordinates.const (asReal (integerPart (g:=g) S)))

lemma shifted {x : Pt J.n} {v : Vec m} (hv : Bounded v 1) {r : ℝ}
    (he : Bounded (inverse S (error P x)) r) : Bounded (slowLift P S x + v) (r+2) := by
  have hh := (floor_reduce (inverse S (constant g))).choose_spec
  rw [slowLift,smooth,map_add]
  intro j
  have hh' := abs_le.mp (hh j)
  simp only [Pi.add_apply,abs_le,integerPart] at hh' ⊢
  constructor <;> linarith only [hh',abs_le.mp (hv j),abs_le.mp (he j)]

def overhead (m : ℕ) (L : ℝ) := 12*(1+m)*L

variable {S}
lemma denom_cap (hL : 100 ≤ L) (hm : (m:ℝ) ≤ L) (hg : S.good L) :
    (denom P S:ℝ) ≤ exp (overhead m L) := by
  rw [denom,Nat.cast_mul]
  apply (mul_le_mul (denominator_le hm hg) (common_le P) (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,overhead]
  linarith only [hL,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (by linarith only [hL] : 0 ≤ L)]

lemma slow_cap (hL : 100 ≤ L) (hm : (m:ℝ) ≤ L) (hn : (J.n:ℝ) ≤ L)
    (hg : S.good L) {x : Pt J.n} (hx : x ∈ J.sites) {v : Vec m} (hv : Bounded v 1) :
    Bounded (slowLift P S x + v) (exp (overhead m L)) := by
  have he : Bounded (error P x) (exp (3*L)) := by
    intro j
    apply (error_le P hx j).trans
    rw [show 3*L = L+2*L by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (hn.trans (by linarith only [add_one_le_exp L])) (exp_pos _).le
  let D := L+(2*m*L+3*L)
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (by linarith only [hL] : 0 ≤ L)
  have hd : 1 ≤ exp D := one_le_exp (by unfold D; linarith only [hL,ht])
  intro j
  apply (shifted P S hv (inv_bound hm hg he) j).trans
  apply le_trans _ (exp_monotone (show D+L ≤ overhead m L by
    unfold D overhead;linarith only [hL,ht]))
  change exp D + 2 ≤ exp (D+L)
  rw [exp_add D L]
  linarith only [hd,mul_le_mul_of_nonneg_left
    (show 3 ≤ exp L by linarith only [hL,add_one_le_exp L]) (exp_pos D).le]

end Phase
end FourTerm
