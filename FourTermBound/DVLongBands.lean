module

public import FourTermBound.DVSegment
public import FourTermBound.DVLongMarginal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace Segment
variable (J : Segment A b) (R : Drawn A)

def bands := Band.atSlice J.fits (Fin.castAdd A.actual) A.sides_long J.small

def indices : Progressions A.longs := restrict J.V (Fin.castAdd A.actual)

def atTime (p : ℕ) {m : ℕ} (r : Pt m) : Vec m := fun i => (r i:ℝ)/T p

def mesh (q : ℕ) : ℝ := 2*J.V.step*(q:ℝ)/T p

def rounding (p : ℕ) (b : ℝ) (q : ℕ) : ℝ := 2*(q:ℝ)*exp b/T p

lemma length (i : Fin A.longs) : 2*(q:ℝ)/J.indices.box.H i ≤ rounding (p:=p) (b:=b) q := by
  have hl := J.fits.length (Fin.castAdd A.actual i)
  change (A.sides (Fin.castAdd A.actual i):ℝ)*exp (-b) ≤ (J.indices.box.H i:ℝ) at hl
  rw [A.sides_long,exp_neg,← div_eq_mul_inv] at hl
  have h₀ : 0 < (J.indices.box.H i:ℝ) := by exact_mod_cast J.indices.box.pos i
  rw [rounding,div_le_div_iff₀ h₀ (time_pos p),mul_assoc _ (exp b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (exp b)]
  exact (div_le_iff₀ (exp_pos _)).mp hl

lemma index_point (x : Pt A.longs) : (J.raw R).fromIndex x = J.indices.point x := rfl

lemma bin_close (hq : 0 < q) {x : Vec A.longs} 
    {r : Pt A.longs} (hr : r ∈ DQ.cube A.longs q) (i : Fin A.longs) :
    |atTime p (J.indices.point (r+J.indices.box.bin x)) i - J.bands.param x i| ≤ J.mesh q := by
  let k := J.indices.box.bin x
  let t := Fin.castAdd A.actual i
  have hb := (J.fits.base t).1
  have hn : ((J.V.base t).toNat:ℝ) = (J.V.base t:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hb
  have hk : (k i:ℝ) ≤ (J.V.len t:ℝ)*x i ∧ (J.V.len t:ℝ)*x i < (k i:ℝ)+1 :=
    Int.floor_eq_iff.mp rfl
  obtain ⟨ha,hb'⟩ := DQ.cube_mem.mp hr i
  have hr₀ : (0:ℝ) ≤ r i := by exact_mod_cast ha
  have hr₁ : (r i:ℝ) < q := by exact_mod_cast hb'
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he : |(r i:ℝ)+k i+1/2-(J.V.len t:ℝ)*x i| ≤ 2*q := by
    rw [abs_le]
    constructor <;> linarith only [hk,hr₀,hr₁,h₁]
  change |((J.V.base t+(J.V.step:ℤ)*(r i+k i):ℤ):ℝ)/T p -
    ((((J.V.base t).toNat:ℝ)-(J.V.step:ℝ)/2)/T p +
      ((J.V.len t:ℝ)*J.V.step/T p)*x i)| ≤ _
  rw [hn,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_add,mesh]
  rw [show ((J.V.base t:ℝ)+J.V.step*((r i:ℝ)+k i))/T p -
    (((J.V.base t:ℝ)-(J.V.step:ℝ)/2)/T p + (J.V.len t:ℝ)*J.V.step/T p*x i) =
    (J.V.step:ℝ)*((r i:ℝ)+k i+1/2-(J.V.len t:ℝ)*x i)/T p by ring,
    abs_div,abs_mul,abs_of_pos (time_pos p),abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (time_pos p).le
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)

end Segment
end DN
end FourTerm
