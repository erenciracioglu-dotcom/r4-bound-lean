module

public import FourTermBound.DVDGProfile

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

lemma horizontal_add (g : Orbit n d k) (x s : Pt n) :
    g.X (x+s) = g.X x + (g.X s - g.X 0) := by
  ext i
  exact sub_eq_iff_eq_add'.mp (increment (g.aff i) s x)

lemma constant_shift (g : Orbit n d k) (i j : Pt n) :
    ∃ (a : Vec d) (p : Pt d), Bounded a 1 ∧ ∀ x, g.X (x+i) = g.X (x+j) + a + asReal p := by
  let w := g.X i - g.X j
  obtain ⟨q,hq⟩ := floor_reduce w
  refine ⟨w + asReal q,-q,hq,fun x => ?_⟩
  have h : asReal (-q) = -asReal q := by ext; simp [asReal]
  rw [horizontal_add,horizontal_add g x j,h]
  unfold w
  abel

lemma center_split {Z : Pt n → ℝ} (hz : Quadratic Z) (x v i j : Pt n) :
    Z (x+v+i) - Z (x+v+j) =
      (Z (x+i)-Z (x+j)) + ((Z (v+i)-Z (v+j)) - (Z i-Z j)) := by
  have h₁ := increment (hz.derivative i) v x
  have h₂ := increment (hz.derivative j) v x
  simp only [zero_add] at h₁ h₂
  linarith only [h₁,h₂]

open DH.ScalarPartner

lemma formula (ht : DJ.Mode F b u T) (g : Orbit n d k) (i j : Pt n) :
    ∃ (a : Vec d) (p : Pt d), Bounded a 1 ∧ ∀ x,
      DJ.modeValue g u T (x+i) * conj (DJ.modeValue g u T (x+j)) =
      kernel (projectedLaw F.G u) T a (g.X (x+j)) *
      wave (Split.center g u (x+i) - Split.center g u (x+j) -
        skew (projectedLaw F.G u) (g.X (x+j)+a) (asReal p) -
        skew (projectedLaw F.G u) a (g.X (x+j))) := by
  obtain ⟨a,p,ha,he⟩ := constant_shift g i j
  refine ⟨a,p,ha,fun x => ?_⟩
  rw [DJ.modeValue,DJ.modeValue,he]
  exact derivative (Split.cov ht) _ _ _ _ _

end DG.Profile
end FourTerm
