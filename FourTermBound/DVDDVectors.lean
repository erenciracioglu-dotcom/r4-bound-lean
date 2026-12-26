module

public import FourTermBound.DVDDTestPhase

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

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

lemma Tube.add (hz : Tube J X z s) (hw : Tube J X w t) : Tube J X (z+w) (s+t) := by
  constructor
  · intro i
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hz.horiz i) (hw.horiz i))
  intro i
  rw [Prod.fst_add,map_add,Prod.snd_add,add_sub_add_comm,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hz.vert i) (hw.vert i))

lemma Tube.smul (hz : Tube J X z s) (a : ℝ) : Tube J X (a • z) (|a| *s) := by
  constructor
  · intro i
    change |a*z.1 i| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz.horiz i) (abs_nonneg _)
  intro i
  rw [show (a • z).1 = a • z.1 from rfl,show (a • z).2 = a • z.2 from rfl,
    map_smul,← smul_sub,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hz.vert i) (abs_nonneg _)

lemma Tube.step (hz : Tube J X (DD.lattice h p) s) (hw : Tube J X (DD.lattice u v) t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 < N) (hn : N*s ≤ r) (hm : M*t ≤ r)
    (i : Pt 1) (hi : i ∈ (strip N hp).sites) (j : ℤ) (hj : j ∈ band M) :
    Tube J X (DD.lattice (DD.step h u i j) (DD.step p v i j)) (2*r) := by
  rw [DD.step,DD.step,lattice_add,lattice_mul,lattice_mul,two_mul]
  have ha : |(i 0:ℝ)| ≤ N := by
    obtain ⟨ha,hb⟩ := ((strip N hp).mem _).mp hi 0
    rw [abs_of_nonneg (by exact_mod_cast ha : 0 ≤ (i 0:ℝ))]
    exact_mod_cast (show i 0 ≤ (N:ℤ) from hb.le)
  have hb : |(j:ℝ)| ≤ M := by exact_mod_cast abs_le.mpr (mem_Icc.mp hj)
  exact ((hz.smul _).mono ((mul_le_mul_of_nonneg_right ha hs).trans hn)).add
    ((hw.smul _).mono ((mul_le_mul_of_nonneg_right hb ht).trans hm))

end DD
end FourTerm
