module

public import FourTermBound.DVDELift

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

abbrev Forms (n : ℕ) := Finset (Pt n → ℝ)

def LinearForms (T : Forms n) := ∀ f ∈ T, Affine f
def Together (T : Forms n) (r : ℝ) (z w : Pt n) :=
  ∀ f ∈ T, ModSmall 1 r (f z - f w)

variable {T U : Forms n} {z w : Pt n}

lemma LinearForms.union (ht : LinearForms T) (hu : LinearForms U) : LinearForms (T ∪ U) :=
  fun f hf => (mem_union.mp hf).elim (ht f) (hu f)

lemma LinearForms.image {ι : Type} (f : ι → Pt n → ℝ) (s : Finset ι)
    (h : ∀ i, Affine (f i)) : LinearForms (s.image f) := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact h i

lemma Together.both (h : Together (T ∪ U) r z w) :
    Together T r z w ∧ Together U r z w :=
  ⟨fun f hf => h f (mem_union_left _ hf),fun f hf => h f (mem_union_right _ hf)⟩

lemma Together.mono (h : Together T r z w) (hu : U ⊆ T) : Together U r z w :=
  fun f hf => h f (hu hf)

lemma Together.grow (h : Together T r z w) (hr : r ≤ L) : Together T L z w :=
  fun f hf => (h f hf).grow hr

lemma unscale (hv : 0 < v) (h : ModSmall 1 r (a/v-b/v)) :
    ∃ z : ℤ, |a-b-v*z| ≤ v*r := by
  obtain ⟨_,⟨z,rfl⟩,he⟩ := h
  refine ⟨z,?_⟩
  rw [Nat.cast_one,one_mul,← sub_div] at he
  have ht := mul_le_mul_of_nonneg_left he hv.le
  rwa [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,mul_div_cancel₀ _ hv.ne'] at ht

lemma unscale_mod (hq : 0 < q) (h : ModSmall 1 r (a/q-b/q)) :
    ModSmall q (q*r) (a-b) := by
  obtain ⟨z,hz⟩ := unscale (by exact_mod_cast hq : (0:ℝ) < q) h
  exact ⟨_,⟨z,rfl⟩,hz⟩

lemma unscale_int {x y : ℤ} (hq : 0 < q) (he : q*r < 1)
    (h : ModSmall 1 r ((x:ℝ)/q-(y:ℝ)/q)) : (q:ℤ) ∣ x-y := by
  obtain ⟨z,hz⟩ := unscale (by exact_mod_cast hq : (0:ℝ) < q) h
  have hm : Times 1 ((x:ℝ)-y-q*z) :=
    ((Times.int x).sub (.int y)).sub (Times.cast (q:=q) ⟨z,rfl⟩)
  exact ⟨z,by exact_mod_cast sub_eq_zero.mp (hm.vanish (hz.trans_lt he))⟩

end DE
end FourTerm
