module

public import FourTermBound.DVDMSite
public import FourTermBound.DVDMCompare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

lemma invisible {u : Pt d} (h : ¬ Visible U.W u) {z : Vec d} (hz : U.W.mem z) :
    character u z = 1 := by
  rw [character,show rowValue u z = 0 from by_contra (fun hn => h ⟨z,hz,hn⟩),wave.zero]

lemma plain (h : Quality U b) {a : Pt d}
    (ha : smallRow a (exp (b^5))) (hv : Visible U.W a) :
    ‖cavg I.sites (fun i => character a (value U.C i))‖ ≤ exp (-(b^9)) := by
  simpa only [wave.zero,mul_one] using site h ha hv (Affine.const 0)

lemma drift (u : Pt d) (v z : Vec d) : character u (v+z) = character u v * character u z := by
  simp only [character,rowValue,Pi.add_apply,mul_add,sum_add_distrib,wave.add]

theorem translate (h : Quality U b) {F : Vec d → ℝ} (hF : Smooth F b)
    {z : Vec d} (hz : U.W.mem z) :
    |avg I.sites (fun i => F (value U.C i)) -
      avg I.sites (fun i => F (value U.C i + z))| ≤ exp (-(b^3)) := by
  apply compare hF h.large I.present I.present
  intro u hu
  simp_rw [drift]
  rw [cavg.mul_right]
  by_cases hv : Visible U.W u
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖character u z‖ = 1 from wave.norm _,mul_one, two_mul]
    exact add_le_add (plain h hu hv) (plain h hu hv)
  rw [invisible (U:=U) hv hz,mul_one,sub_self,norm_zero]
  positivity

end DM
end FourTerm
