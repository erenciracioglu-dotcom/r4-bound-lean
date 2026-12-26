module

public import FourTermBound.DVDDBinary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD.Binary
variable {n k l : ℕ} {F : Pt n → ℝ → Prop} {D r : ℝ}
  {S : Finset (Pt n)} {Y : Fin k → Pt n} {ω : Fin k → ℝ}

def half (x : Pt n) : Pt n := fun i => x i / 2

lemma twice {x y : Pt n} (h : bits x = bits y) :
    (half x - half y) + (half x - half y) = x-y := by
  ext i
  have he := (ZMod.intCast_eq_intCast_iff' (x i) (y i) 2).mp (congrFun h i)
  norm_num at he
  simp only [Pi.add_apply,Pi.sub_apply,half]
  omega

lemma largest (hs : S.Nonempty) : ∃ U ⊆ S, U.Nonempty ∧
    (∀ x ∈ U, ∀ y ∈ U, bits x = bits y) ∧
    S.card ≤ (U.image half).card * (S.image bits).card := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (S.image bits)
    (fun z => (S.filter fun x => bits x = z).card) (hs.image _)
  let U := S.filter fun x => bits x = z
  have hu (x) (hx : x ∈ U) : bits x = z := (mem_filter.mp hx).2
  have he (x) (hx : x ∈ U) (y) (hy : y ∈ U) := (hu x hx).trans (hu y hy).symm
  have hc : (U.image half).card = U.card := by
    apply card_image_iff.mpr
    intro x hx y hy hxy
    have h := twice (he x hx y hy)
    rw [hxy,sub_self,zero_add] at h
    exact sub_eq_zero.mp h.symm
  refine ⟨U,filter_subset _ _,?_,he,?_⟩
  · obtain ⟨x,hx,ha⟩ := mem_image.mp hz
    exact ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
  rw [hc]
  exact card_le_mul_card_image_of_maps_to (f:=bits)
    (fun x hx => mem_image_of_mem bits hx) _ hm

end DD.Binary
end FourTerm
