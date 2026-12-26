module

public import FourTermBound.DVDDFreeze
public import FourTermBound.DVDDPolar
public import FourTermBound.DVDDOrdinary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

variable {Y : Pt m → ℝ} {P₀ : Bi (Twin m d)}

lemma lattice_add (t u : Pt m) (p r : Pt d) :
    lattice (t+u) (p+r) = lattice t p + lattice u r :=
  Prod.ext (funext fun _ => Int.cast_add _ _) (funext fun _ => Int.cast_add _ _)

lemma lattice_mul (t : Pt m) (p : Pt d) (a : ℤ) :
    lattice (a • t) (a • p) = (a:ℝ) • lattice t p := by
  ext <;> simp [lattice,asReal]

lemma Polar.raw_at (hp : Polar G A Y P₀) (c : Vec d) (t : Pt m) (p : Pt d) :
    raw G A c Y t p =
    P₀ (lattice t p) (lattice t p)/2 + (Y t-high Y t) - G.cross c (asReal p) 0 := by
  rw [lattice,hp.eval,raw,cross_sum,Pi.add_apply]
  ring

lemma Polar.difference (hp : Polar G A Y P₀) (hy : Quadratic Y) (c : Vec d)
    (t u : Pt m) (p r : Pt d) :
    raw G A c Y (t+u) (p+r) = raw G A c Y t p + raw G A c Y u r -
      raw G A c Y 0 0 + P₀ (lattice t p) (lattice u r) := by
  have hh := increment (high.remainder hy) u t
  have h₀ : lattice (0:Pt m) (0:Pt d) = 0 := by simp [lattice,asReal_zero]
  rw [hp.raw_at,hp.raw_at,hp.raw_at,hp.raw_at,lattice_add,h₀,map_zero,
    asReal_zero,Law.cross_zero,Pi.zero_apply,
    show asReal (p+r) = asReal p+asReal r from funext fun _ => Int.cast_add _ _,
    cross_sum',Pi.add_apply]
  simp only [map_add,LinearMap.add_apply]
  rw [hp.symm (lattice u r) (lattice t p)]
  linarith only [hh]

def step (t u : Pt m) (x : Pt 1) (a : ℤ) := x 0 • t + a • u

lemma step_next (t u : Pt m) (x : Pt 1) (a : ℤ) :
    step t u (x+axis 0) a = step t u x a + t := by
  simp [step,axis,add_smul]
  abel

def tested (G : Law d 1) (X : Line m d) (c : Vec d) (Z : Pt m → ℝ)
    (t u : Pt m) (p r : Pt d) (v : Pt m) (w : Pt d) (x : Pt 1) (a : ℤ) :=
  raw G X c Z (v+step t u x a) (w+step p r x a)

theorem Polar.tested (hp : Polar G A Y P₀) (hy : Quadratic Y) (c : Vec d)
    (t u : Pt m) (p r : Pt d) (v : Pt m) (w : Pt d) :
    Mixed (DD.tested G A c Y t u p r v w) (P₀ (lattice t p) (lattice u r)) := by
  intro x a b
  unfold DD.tested
  rw [step_next,step_next,step_next,step_next,
    ← add_assoc v,← add_assoc w,← add_assoc v (step t u x b),← add_assoc w (step p r x b)]
  rw [hp.difference hy c _ t _ p,hp.difference hy c (v+step t u x b) t _ p]
  simp only [step,lattice_add,lattice_mul,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  rw [hp.symm (lattice u r) (lattice t p)]
  ring

end DD
end FourTerm
