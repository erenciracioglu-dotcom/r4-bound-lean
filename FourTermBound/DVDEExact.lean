module

public import FourTermBound.DVDEFiberMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}


/-- Add the last site precisely on those axes where it fits. -/
def exactBox (I : Box) (V : Progressions I.n) : Progressions I.n where
  step := V.step
  positive := V.positive
  base := V.base
  len i := V.len i + if V.base i + V.step*(V.len i:ℤ) < I.H i then 1 else 0
  nonempty i := Nat.add_pos_left (V.nonempty i) _

lemma exactBox.ge (I : Box) (V : Progressions I.n) (i : Fin I.n) :
    V.len i ≤ (exactBox I V).len i := Nat.le_add_right _ _

lemma Child.exact_iff (hv : Child I D o q V) (i : Fin I.n) (z : ℤ) :
    z < ((exactBox I V).len i:ℤ) ↔
      z < (V.len i:ℤ)+1 ∧ V.base i + V.step*z < I.H i := by
  have hh : (V.step:ℤ)*V.len i ≤ I.H i := by
    rw [hv.lengths]
    exact_mod_cast Nat.mul_div_le (I.H i) V.step
  have hb := hv.base i
  by_cases hz' : z < (V.len i:ℤ)
  · have ht := mul_le_mul_of_nonneg_left (show z+1 ≤ (V.len i:ℤ) by omega)
      (Int.natCast_nonneg V.step)
    rw [mul_add,mul_one] at ht
    have he := exactBox.ge I V i
    omega
  by_cases ha : V.base i + V.step*(V.len i:ℤ) < I.H i
  · simp only [exactBox,ite_eq_left ha,Nat.cast_add,Nat.cast_one]
    exact ⟨fun hc => ⟨hc,by rwa [show z = (V.len i:ℤ) by omega]⟩,fun hc => hc.1⟩
  simp only [exactBox,ite_eq_right ha,add_zero]
  exact ⟨fun h => (hz' h).elim,fun hc => (ha (by rw [← show z = (V.len i:ℤ) by omega]; exact hc.2)).elim⟩

lemma Child.exact (hv : Child I D o q V) (ha : Matches V.step V.base p) :
    (exactBox I V).support = fiber I V.step p := by
  ext z
  constructor
  · intro hz
    rw [(exactBox I V).mem_support] at hz
    have ht (i : Fin I.n) : 0 ≤ z i ∧ z i < I.H i ∧ (V.step:ℤ) ∣ z i - V.base i := by
      obtain ⟨v,hv',he⟩ := mem_image.mp (hz i)
      have hl := mem_Ico.mp hv'
      change V.base i + V.step*v = z i at he
      rw [← he,add_sub_cancel_left]
      exact ⟨add_nonneg (hv.base i).1 (mul_nonneg (Int.natCast_nonneg _) hl.1),
        ((hv.exact_iff i v).mp hl.2).2,dvd_mul_right _ _⟩
    exact mem_fiber.mpr ⟨(I.mem _).mpr fun i => ⟨(ht i).1,(ht i).2.1⟩,
      Matches.trans (fun i => (ht i).2.2) ha⟩
  intro hz
  have he := hv.covers ha hz
  rw [(extra V).mem_support] at he
  rw [(exactBox I V).mem_support]
  intro i
  obtain ⟨v,hv',ht⟩ := mem_image.mp (he i)
  have hl := mem_Ico.mp hv'
  have hw := ((I.mem _).mp (mem_fiber.mp hz).1 i).2
  rw [← ht] at hw
  exact mem_image.mpr ⟨v,mem_Ico.mpr ⟨hl.1,(hv.exact_iff i v).mpr
    ⟨by simpa [extra] using hl.2,hw⟩⟩,ht⟩

end Branch

end DE
end FourTerm
