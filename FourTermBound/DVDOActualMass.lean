module

public import FourTermBound.DVDOSpacePrice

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

def tagged (x : LongTable A j) (m : Assign A j (modulus x)) (Z : Table I.n j)
    (y : ActualTable A j) :=
  if pattern x y=m then outputAtoms A (observed A Z) y else 0

lemma literal_mass {n m l : ℕ} (G : Blocks n m l) (s : Fin m → ℝ)
    (hs : ∀ i, 0 ≤ s i) (z : Fin m → Pos j → ℤ) (Y : Table n j) :
    (‖Series.outputs G s z Y‖:ℂ) = Series.outputs G s z Y := by
  rw [Series.outputs,norm_prod,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [Series.literal]
  split
  · rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs i),Complex.ofReal_pow]
  simp

lemma atom_mass (A : Chart p w U) (z : Vectors A j) (y : ActualTable A j) :
    (‖outputAtoms A z y‖:ℂ) = outputAtoms A z y := by
  unfold outputAtoms Series.joinedOutputs
  rw [norm_mul,Complex.ofReal_mul]
  exact congrArg₂ (· * ·)
    (literal_mass _ (DJ.squares A.large.N) (fun i => sq_nonneg (A.large.N i)) _ _)
    (literal_mass _ (DJ.squares A.small.N) (fun i => sq_nonneg (A.small.N i)) _ _)

lemma tag_mass (x : LongTable A j) (m : Assign A j (modulus x)) (Z : Table I.n j)
    (y : ActualTable A j) : (‖tagged x m Z y‖:ℂ) = tagged x m Z y := by
  unfold tagged
  split
  · exact atom_mass _ _ _
  simp

lemma tag_avg (x : LongTable A j) (m : Assign A j (modulus x)) (Z : Table I.n j) :
    cavg (cubes j (actual (A:=A) V)) (tagged x m Z) = outputAvg A V m (observed A Z) := by
  apply cavg.congr
  intro Y _
  have he : pattern x Y = Series.congruent (modulus x) Y := rfl
  simp only [tagged,he]

include call in
lemma mass_bound (hj : j ≤ 3) (hv : DI.Slice b A.box V)
    (hb : B p ≤ b) (hd : DualBounds A b) (m : Assign A j (modulus x))
    (hz : ∀ s, innerSite A (site (I:=I) Z s)) :
    avg (cubes j (actual (A:=A) V)) (fun y => ‖tagged x m Z y‖) ≤ exp (b^22) := by
  have hw : 0 ≤ w := call.width.le
  have h := (actual_series call hj hv hb m).2.2.2 (observed A Z)
    (observed_range call hd (A.big.trans hb) hj (fun s => inner_here hw (hz s)))
  have he : ((avg (cubes j (actual (A:=A) V)) (fun y => ‖tagged x m Z y‖):ℝ):ℂ) =
      outputAvg A V m (observed A Z) := by
    rw [← cavg.cast]
    simp only [tag_mass,tag_avg]
  have hh := h.1
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

end LiftLaw
end DN
end FourTerm
