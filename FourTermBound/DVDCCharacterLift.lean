module

public import FourTermBound.DVDCMasks
public import FourTermBound.DVWave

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

lemma Char.ne (hc : Char χ) (x : G) : χ x ≠ 0 := norm_pos_iff.mp (by rw [hc.unit];norm_num)

lemma Char.start (hc : Char χ) : χ 0 = 1 := by
  apply mul_left_cancel₀ (hc.ne 0)
  rw [mul_one,← hc.add,add_zero]

lemma Char.agree (ha : Char χ) (hb : Char χ') (T : Pt n →+ G)
    (he : ∀ i, χ (T (axis i)) = χ' (T (axis i))) (x : Pt n) : χ (T x) = χ' (T x) := by
  let A : AddSubgroup G := {
    carrier := {z | χ z = χ' z}
    zero_mem' := ha.start.trans hb.start.symm
    add_mem' := by
      intro a b ha' hb'
      change χ (a+b) = χ' (a+b)
      rw [ha.add,hb.add,show χ a = χ' a from ha',show χ b = χ' b from hb']
    neg_mem' := by
      intro a ha'
      change χ (-a) = χ' (-a)
      apply mul_left_cancel₀ (ha.ne a)
      rw [← ha.add,show χ a = χ' a from ha',← hb.add,add_neg_cancel,ha.start,hb.start] }
  change T x ∈ A
  rw [split_point x,map_sum]
  exact A.sum_mem fun i _ => (map_zsmul T (x i) _).symm ▸ A.zsmul_mem (he i) (x i)

lemma wave_char : Char wave := ⟨wave.norm,wave.add⟩

lemma Char.pulled (hc : Char χ) (T : Pt n →+ G) : Char (fun x => χ (T x)) :=
  ⟨fun x => hc.unit _,fun x y => by rw [map_add,hc.add]⟩

lemma wave_form (a : Vec n) : Char (fun x => wave (form 0 a x)) := by
  refine ⟨fun x => wave.norm _,fun x y => ?_⟩
  simp only [form,zero_add,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,wave.add]

lemma Char.lift (hc : Char χ) (T : Pt n →+ G) :
    ∃ a : Vec n, ∀ x, χ (T x) = wave (form 0 a x) := by
  let a : Vec n := fun j => (χ (T (axis j))).arg / (2*π)
  refine ⟨a,(hc.pulled T).agree (wave_form a) (AddMonoidHom.id _) ?_⟩
  intro i
  have hr : form 0 a (axis i) = a i := by simp [form,axis,Pi.single_apply]
  change χ (T (axis i)) = wave (form 0 a (axis i))
  rw [hr,wave,show 2*π*a i = (χ (T (axis i))).arg from
    mul_div_cancel₀ _ (by positivity)]
  simpa only [hc.unit,Complex.ofReal_one,one_mul] using
    (Complex.norm_mul_exp_arg_mul_I (χ (T (axis i)))).symm

end DC
end FourTerm
