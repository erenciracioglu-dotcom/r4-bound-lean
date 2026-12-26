module

public import FourTermBound.DVDCCharacterLift
public import FourTermBound.DVDCInserted

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open Grid
variable {G : Type} [AddCommGroup G] {χ χ' : G → ℂ} {n m : ℕ}

open Extra

lemma wave_unit (i s : Bool) : Extra.Unit (mask wave i s) where
  cap x := by
    have hp := wave_char.mask_bound i s x
    constructor <;> linarith only [hp.1,hp.2]
  period x z := by simp [mask,wave.add]
  lip x y := by
    have hr := abs_le.mp ((Complex.abs_re_le_norm (wave x-wave y)).trans (wave.variation x y))
    have hi := abs_le.mp ((Complex.abs_im_le_norm (wave x-wave y)).trans (wave.variation x y))
    simp only [Complex.sub_re,Complex.sub_im] at hr hi
    cases i <;> cases s <;> simp only [mask,Bool.false_eq_true,ite_false,ite_true,abs_le] <;>
      constructor <;> linarith only [hr.1,hr.2,hi.1,hi.2]

lemma Char.expression (hc : Char χ) (T : Pt n →+ G) (i s : Bool) :
    ∃ V : Pt n → ℝ, Affine V ∧ ∀ x, mask χ i s (T x) = mask wave i s (V x) := by
  obtain ⟨a,ha⟩ := hc.lift T
  exact ⟨form 0 a,⟨0,a,rfl⟩,fun x => by simp only [mask,ha]⟩

variable {d k : ℕ} {F : Test d k} {B : ℝ}

theorem Char.multiply (hc : Char χ) (T : Pt n →+ G) (i s : Bool)
    (g : Orbit n d k) (hf : Data F B) :
    ∃ (J : Test (d+1) k) (g' : Orbit n (d+1) k), Data J (B+2) ∧
      ∀ x, g'.test J x = mask χ i s (T x) * g.test F x := by
  obtain ⟨V,hV,he⟩ := hc.expression T i s
  refine ⟨put F (wave_unit i s),place g hV,put_data _ hf,fun x => ?_⟩
  rw [evaluate,he]

end DC
end FourTerm
