module

public import FourTermBound.DVDNWindow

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

/-- Half-step extension of a long progression at a log budget b.
It applies also to intervals inside the original DS slice. -/
structure Band (b : ℝ) (n : ℕ) where
  left : Vec n
  width : Vec n
  lo : ∀ i, exp (-b) ≤ width i
  hi : ∀ i, width i ≤ 2
  lower : ∀ i, -1 ≤ left i
  upper : ∀ i, left i + width i ≤ 2

namespace Band
variable (J : Band b n)

def param (x : Vec n) (i : Fin n) := J.left i + J.width i * x i

lemma pos (i : Fin n) : 0 < J.width i := (exp_pos _).trans_le (J.lo i)

lemma range {x : Vec n} (hx : UnitBox x) (i : Fin n) :
    |J.param x i| ≤ 2 := by
  rw [param,abs_le]
  have hw := J.pos i
  constructor
  · linarith only [J.lower i,mul_nonneg hw.le (hx i).1]
  · linarith only [J.upper i,mul_le_of_le_one_right hw.le (hx i).2]

def atSlice {V : Progressions I.n} (hv : DI.Slice b I V) (e : Fin n → Fin I.n)
    (he : ∀ i, I.H (e i) = T p) (ht : (V.step:ℝ) ≤ T p) : Band b n where
  left i := (((V.base (e i)).toNat:ℝ)-(V.step:ℝ)/2)/T p
  width i := (V.len (e i):ℝ)*V.step/T p
  lo i := by
    rw [le_div_iff₀ (time_pos p),mul_comm]
    have hh := hv.length (e i)
    rw [he i] at hh
    exact hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ V.step from V.positive)))
  hi i := by
    have hh := hv.last (e i)
    rw [he i] at hh
    have he' : (V.len (e i):ℝ)*(V.step:ℝ) ≤ (T p:ℝ)+V.step := by
      have hi : (V.len (e i):ℤ)*(V.step:ℤ) ≤ (T p:ℤ)+V.step := by
        linarith only [hh,(hv.base (e i)).1]
      exact_mod_cast hi
    rw [div_le_iff₀ (time_pos p)]
    linarith only [ht,he']
  lower i := by
    rw [le_div_iff₀ (time_pos p)]
    linarith only [ht,time_pos p,Nat.cast_nonneg (α:=ℝ) (V.base (e i)).toNat]
  upper i := by
    have hh := hv.last (e i)
    rw [he i] at hh
    have ha : ((V.base (e i)).toNat:ℤ)+(V.len (e i):ℤ)*V.step ≤ (T p:ℤ)+V.step := by
      rw [Int.toNat_of_nonneg (hv.base (e i)).1]
      linarith only [hh]
    have he' : ((V.base (e i)).toNat:ℝ)+(V.len (e i):ℝ)*V.step ≤ (T p:ℝ)+V.step := by
      exact_mod_cast ha
    rw [← add_div,div_le_iff₀ (time_pos p)]
    linarith only [ht,he',time_pos p]

end Band
end DN
end FourTerm
