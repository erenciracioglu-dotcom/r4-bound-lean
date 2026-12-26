module

public import FourTermBound.DVDGProfileSplit
public import FourTermBound.DVDGProfileForm
public import FourTermBound.DVDGCubeReturn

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

open DH.ScalarPartner

theorem simple (ht : DJ.Mode F (b^2) u T) (hf : Data F b) (hb : 100 ≤ b) (g : Orbit n d k) :
    Axes.simple (DJ.modeValue g u T) (exp (b^24)) (exp (-(b^21))) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hu : smallRow u (exp (b^10)) := by simpa only [← pow_mul] using ht.small
  have hs : b ≤ b^10 := le_self_pow₀ hp (by decide)
  have he := Cubes.gap hb (by decide : 10 < 21)
  have hg : LowLaw (projectedLaw F.G u) (b^21) :=
    (projected_low F.G u (law_height hf le_rfl) (hf.central.trans hs) hu).raise
      (by linarith only [he,hs,hb])
  have hm : (d:ℝ)*(101*b^21) ≤ b^24 := by
    apply (mul_le_mul_of_nonneg_right hf.horiz (by positivity : 0 ≤ 101*b^21)).trans
    linarith only [boost hb (by decide : 21+3 ≤ 24),show 0 ≤ b*b^21 by positivity]
  intro x v w t i j
  obtain ⟨a,X,Y,p,q,ha,h⟩ := profile_form ht g x (t i) (t j) v w
  exact separate ht hg (Split.cov ht) (pow_le_pow_right₀ hp (by decide))
    (by linarith only [hb,hs,he]) ha hm X Y p q h

end DG.Profile
end FourTerm
