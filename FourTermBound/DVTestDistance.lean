module

public import FourTermBound.DVLeftMetric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}
abbrev Point (d k : ℕ) := Vec d × Vec k
variable {G : Law d k} {x y z : Point d k}

/-- Pseudometric determined by all right-invariant tests on one law
with a fixed data bound. It does not use the test being approximated. -/
def diffs (G : Law d k) (R : ℝ) (x y : Point d k) : Set ℝ :=
  insert 0 {r | ∃ F : Test d k, F.G = G ∧ Data F R ∧ |F.read x-F.read y| = r}

def rho (G : Law d k) (R : ℝ) (x y : Point d k) := sSup (diffs G R x y)

lemma zero_mem : (0:ℝ) ∈ diffs G R x y := Set.mem_insert _ _

lemma diff_bound : BddAbove (diffs G R x y) := by
  refine ⟨1,?_⟩
  rintro t (rfl | ⟨F,_,_,rfl⟩)
  · exact zero_le_one
  have hx := F.read_cap x
  have hy := F.read_cap y
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

lemma rho_nn : 0 ≤ rho G R x y := le_csSup diff_bound zero_mem

lemma dominates (hF : F.G = G) (hf : Data F R) (x y : Point d k) :
    |F.read x-F.read y| ≤ rho G R x y :=
  le_csSup diff_bound (Set.mem_insert_of_mem _ ⟨F,hF,hf,rfl⟩)

lemma rho_le (hr : 0 ≤ r) (h : ∀ F : Test d k, F.G = G → Data F R →
    |F.read x-F.read y| ≤ r) : rho G R x y ≤ r := by
  apply csSup_le ⟨_,zero_mem⟩
  rintro t (rfl | ⟨F,hg,hf,rfl⟩)
  · exact hr
  exact h F hg hf

lemma symm : rho G R x y = rho G R y x := by
  have he (x y : Point d k) : rho G R x y ≤ rho G R y x := by
    apply rho_le rho_nn
    intro F hg hf
    rw [abs_sub_comm]
    exact dominates hg hf _ _
  exact le_antisymm (he x y) (he y x)

lemma triangle (y : Point d k) :
    rho G R x z ≤ rho G R x y + rho G R y z := by
  apply rho_le (add_nonneg rho_nn rho_nn)
  intro F hg hf
  exact (abs_sub_le _ _ _).trans (add_le_add (dominates hg hf _ _) (dominates hg hf _ _))

lemma compare (z : Point d k) : |rho G R x z-rho G R y z| ≤ rho G R x y := by
  have h₁ := triangle (x:=x) (G:=G) (R:=R) (z:=z) y
  have h₂ := triangle (x:=y) (G:=G) (R:=R) (z:=z) x
  rw [symm (x:=y) (y:=x)] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end DI.Cover
end FourTerm
