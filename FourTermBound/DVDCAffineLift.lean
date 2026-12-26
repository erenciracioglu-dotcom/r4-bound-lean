module

public import FourTermBound.DVDCCharacterLift
public import FourTermBound.DVDCTorus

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

variable {Γ : G → Vec m} {φ : Vec m → ℝ} {p K : ℝ} {T : G → ℝ}

lemma angle_equal {x y : ℝ} (h : wave x = wave y) : ∃ z : ℤ, x = y+z := by
  have ht : wave (x-y) = 1 := by
    apply mul_right_cancel₀ (wave_char.ne y)
    rw [← wave.add,sub_add_cancel,one_mul,h]
  have hh := wave.lower (x-y)
  rw [ht,sub_self,norm_zero] at hh
  have hs : residual (x-y) = 0 := abs_nonpos_iff.mp (by linarith only [hh])
  unfold residual at hs
  exact ⟨nearest (x-y),by linarith only [hs]⟩

lemma freq_char (hc : ∀ x y z, ByInt (Γ (x+y) - Γ x) (Γ (z+y) - Γ z))
    (i : Fin m) : Char (fun x => wave (Γ x i - Γ 0 i)) := by
  refine ⟨fun _ => wave.norm _,fun x y => ?_⟩
  obtain ⟨b,hb⟩ := hc x y 0
  have hi := congrFun hb i
  simp only [Pi.sub_apply,Pi.add_apply,asReal,zero_add] at hi
  rw [show Γ (x+y) i - Γ 0 i = Γ x i-Γ 0 i+(Γ y i-Γ 0 i)+b i by linarith only [hi],
    wave.add,wave.integer,mul_one,wave.add]

lemma phase_lift (hc : ∀ x y z, ByInt (Γ (x+y) - Γ x) (Γ (z+y) - Γ z))
    (P : Pt n →+ G) :
    ∃ X : Pt n → Vec m, (∀ i, Affine (fun x => X x i)) ∧ ∀ x, ByInt (Γ (P x)) (X x) := by
  choose a ha using fun i => (freq_char hc i).lift P
  refine ⟨fun x i => form (Γ 0 i) (a i) x,fun i => ⟨_,_,rfl⟩,fun x => ?_⟩
  choose b hb using fun i => angle_equal (ha i x)
  refine ⟨b,funext fun i => ?_⟩
  have ht := hb i
  simp only [form,zero_add] at ht
  simp only [Pi.add_apply,asReal,form]
  linarith only [ht]

end DC
end FourTerm
