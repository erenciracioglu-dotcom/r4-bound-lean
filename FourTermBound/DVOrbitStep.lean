module

public import FourTermBound.DVReindex
public import FourTermBound.DVSmallMotion
public import FourTermBound.DVPackSlope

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

def increment (g : Orbit n d k) (s : Pt n) : Vec d := g.X s - g.X 0
def rem (g : Orbit n d k) (s : Pt n) (p : Pt d) := increment g s - asReal p

lemma increment_eq (g : Orbit n d k) (s t : Pt n) :
    g.X (t+s) = g.X t + increment g s := by
  funext i
  obtain ⟨L,hL⟩ := (g.aff i).linear_exists
  simp only [increment,Pi.add_apply,Pi.sub_apply]
  rw [hL (t+s),hL t,hL s,map_add]
  ring

def orbitStep (F : Test d k) (g : Orbit n d k) (s : Pt n) (p : Pt d) (x : Pt n) :=
  let ρ := rem g s p
  (g.Z (x+s)-g.Z x) - F.G.cross ρ (g.X x) - F.G.cross (g.X x+ρ) (asReal p)

theorem step_affine (F : Test d k) (g : Orbit n d k) (s : Pt n) (p : Pt d) (j : Fin k) :
    Affine (fun t => orbitStep F g s p t j) := by
  let ρ := rem g s p
  refine Affine.sub (Affine.sub ((g.quad j).derivative s) ?_) ?_
  · exact Affine.sum univ _ fun i => Affine.sum univ _ fun l =>
      (g.aff l).mul_left ((F.G.Ω j i l:ℝ)*ρ i)
  · exact Affine.sum univ _ fun i => Affine.sum univ _ fun l =>
      (((g.aff i).add (Affine.const (ρ i))).mul_left (F.G.Ω j i l)).mul_right _

lemma row_affine {f : Pt n → Vec k} (h : ∀ i, Affine (fun t => f t i)) (u : Pt k) :
    Affine (fun t => rowValue u (f t)) :=
  Affine.sum univ _ fun i => (h i).mul_left _

lemma char_sub (u : Pt k) (x y : Vec k) :
    rowValue u (x-y) = rowValue u x - rowValue u y := by
  simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma Mode.step (ht : Mode F b u T) (h : Data F b) (hε : 0 ≤ ε) (he : ε ≤ 1)
    {s : Pt n} {p : Pt d} (hr : Bounded (rem g s p) ε) (x : Pt n) :
    ‖modeValue g u T (x+s) - modeValue g u T x * wave (rowValue u (orbitStep F g s p x))‖ ≤
      motionCost b ε d k := by
  let ρ := rem g s p
  have hx : g.X (x+s) = g.X x + ρ + asReal p := by
    rw [increment_eq,add_assoc,show ρ+asReal p = increment g s by
      exact sub_add_cancel _ _]
  have he' : rowValue u (g.Z x) + rowValue u (orbitStep F g s p x) =
      (-omega F u ρ (g.X x) + -omega F u (g.X x+ρ) (asReal p)) + rowValue u (g.Z (x+s)) := by
    simp only [orbitStep,char_sub,omega,ρ]
    ring
  rw [modeValue,modeValue,hx,mul_assoc,← wave.add,he',wave.add,← mul_assoc,
    ← sub_mul,norm_mul,wave.norm,mul_one]
  exact ht.full_motion h hε he hr _ _

def output (R : Blocks n a l) (U : Progressions n) (x : Pt n) := R.products (U.point x)

def testWave (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (u : Pt k)
    (T : Vec d → ℂ) (ν : Vec a) (x : Pt n) :=
  modeValue (U.reindex g) u T x * wave (rowValue (output R U x) ν)

lemma coeff_eq (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k)
    (M : Fin a → ℕ) (u : Pt k) (T : Vec d → ℂ) (m : Pt a) :
    coeff R U g M u T m = cavg U.box.sites (testWave R U g u T (freq M m)) :=
  U.average _

lemma Mode.wave_cap (ht : Mode F b u T) (ν : Vec a) (x : Pt n) :
    ‖testWave R U g u T ν x‖ ≤ 1 := by
  simpa only [testWave,modeValue,norm_mul,wave.norm,mul_one] using ht.cap ((U.reindex g).X x)

def phase (R : Blocks n a l) (U : Progressions n) (g : Orbit n d k) (F : Test d k)
    (u : Pt k) (ν : Vec a) (s : Pt n) (p : Pt d) (x : Pt n) :=
  rowValue u (orbitStep F (U.reindex g) s p x) +
    rowValue (output R U (x+s)-output R U x) ν

lemma Mode.phase (ht : Mode F b u T) (h : Data F b) (hε : 0 ≤ ε) (he : ε ≤ 1)
    {s : Pt n} {p : Pt d} (hr : Bounded (rem (U.reindex g) s p) ε) (ν : Vec a) (x : Pt n) :
    ‖testWave R U g u T ν (x+s) - testWave R U g u T ν x *
      wave (DJ.phase R U g F u ν s p x)‖ ≤ motionCost b ε d k := by
  let A := rowValue u (orbitStep F (U.reindex g) s p x)
  let L := fun y => rowValue (output R U y) ν
  have he' : L x + DJ.phase R U g F u ν s p x = A + L (x+s) := by
    unfold L DJ.phase A
    rw [row_sub]
    ring
  rw [testWave,testWave,mul_assoc,← wave.add]
  change ‖_ - _ * wave (L x+_)‖ ≤ _
  rw [he',wave.add,← mul_assoc]
  unfold L
  rw [← sub_mul,norm_mul,wave.norm,mul_one]
  exact ht.step h hε he hr _

end DJ
end FourTerm
