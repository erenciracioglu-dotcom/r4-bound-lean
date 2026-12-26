module

public import FourTermBound.DVDDArray
public import FourTermBound.DVDDSection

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

/-- The anisotropic norm ball used in DD §2. -/
structure Tube (J : Box) (X : Line J.n d) (z : Twin J.n d) (s : ℝ) : Prop where
  horiz : ∀ i, |z.1 i| ≤ s * J.H i
  vert : Bounded (extend X z.1 - z.2) s

lemma Tube.mono (hz : Tube J X z s) (hs : s ≤ t) : Tube J X z t :=
  ⟨fun i => (hz.horiz i).trans (mul_le_mul_of_nonneg_right hs (by positivity)),
    fun i => (hz.vert i).trans hs⟩

lemma Tube.vertical {y : Vec d} (hs : 0 ≤ s) (hy : Bounded y s) :
    Tube J X (DD.vertical J.n y) s := by
  refine ⟨fun i => ?_,?_⟩
  · simp only [DD.vertical,Pi.zero_apply,abs_zero]
    positivity
  intro i
  simpa only [DD.vertical,map_zero,zero_sub,Pi.neg_apply,abs_neg] using hy i

lemma Tube.lattice {x : Pt J.n} {p : Pt d} :
    Tube J X (DD.lattice x p) s ↔ (∀ i, |(x i:ℝ)| ≤ s*J.H i) ∧ Bounded (X x-asReal p) s := by
  rw [← extend_at X x]
  exact ⟨fun h => ⟨h.horiz,h.vert⟩,fun h => ⟨h.1,h.2⟩⟩

lemma Tube.section_at {S : Line J.n d} (h : Slow J L (X-S : Line J.n d))
    (hL : 0 ≤ L) {y} (hy : y ∈ J.sites) : Tube J X (graph S y) (exp L) := by
  refine ⟨fun i => ?_,?_⟩
  · change |(y i:ℝ)| ≤ _
    obtain ⟨hp,hb⟩ := (J.mem _).mp hy i
    rw [abs_of_nonneg (by exact_mod_cast hp : 0 ≤ (y i:ℝ))]
    exact le_trans (by exact_mod_cast hb.le : (y i:ℝ) ≤ J.H i)
      (le_mul_of_one_le_left (by positivity) (one_le_exp hL))
  change Bounded (extend X (asReal y)-S y) _
  rw [extend_at]
  exact h y hy

def VerticalGenerators (U : Submodule ℝ (Twin m d)) (L : ℝ) :=
  ∀ y, vertical m y ∈ U → y ∈ Submodule.span ℝ
    {z | vertical m z ∈ U ∧ Bounded z (exp L) ∧ ∃ p, z = asReal p}

def Short (J : Box) (X : Line J.n d) (V : Submodule ℝ (Twin J.n d)) (B : ℝ) :=
  V ≤ Submodule.span ℝ {z | z ∈ V ∧ Tube J X z (exp (-B)) ∧ ∃ t p, z = lattice t p}

end DD
end FourTerm
