module

public import FourTermBound.DVXCubeCorners
public import FourTermBound.DVXSliceFourth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

lemma lift_total (I : Box) (f : Pt I.n → ℂ) : ∑ u, lift I f u = ∑ x ∈ I.sites, f x := by
  have h := lift_sum I f (fun _ => 1)
  simp only [mul_one] at h
  exact h

/-- The eighth power of a sum over the box is at most the fourth power of the
size of the padded group times the sum over the 3-cubes of the box. -/
theorem box_eighth (I : Box) (f : Pt I.n → ℂ) :
    ‖∑ x ∈ I.sites, f x‖^8 ≤ (Fintype.card (Padded I) : ℝ)^4 *
      (∑ q ∈ octs I.sites, octTerm f q).re := by
  have h := group_eighth (pairing I) (lift I f)
  rw [cube_lift,lift_total] at h
  exact h

variable {m : ℕ}

/-- The corners of a 3-cube, by index. -/
def sliceOct (V : Progressions m) (q : (Pt m × Pt m × Pt m) × Pt m) :
    (Pt m × Pt m × Pt m) × Pt m :=
  (sliceTriple V q.1,slicePt V q.2)

lemma sliceOct_inj (V : Progressions m) : Function.Injective (sliceOct V) := by
  rintro ⟨t,e⟩ ⟨t',e'⟩ h
  simp only [sliceOct,Prod.mk.injEq] at h
  rw [triple_inj V h.1,slice_inj V h.2]

lemma slice_shift (V : Progressions m) (a b e : Pt m) :
    slicePt V e + (slicePt V b - slicePt V a) = slicePt V (e + (b - a)) := by
  funext i
  simp only [slicePt,Pi.add_apply,Pi.sub_apply]
  ring

lemma slice_far (V : Progressions m) (a b c e : Pt m) :
    slicePt V e + (slicePt V b + slicePt V c - slicePt V a - slicePt V a) =
      slicePt V (e + (b + c - a - a)) := by
  funext i
  simp only [slicePt,Pi.add_apply,Pi.sub_apply]
  ring

/-- The 3-cubes of a product of progressions are the images of the 3-cubes
of its box of indices. -/
lemma slice_octs (V : Progressions m) :
    octs V.support = (octs (sliceBox V).sites).image (sliceOct V) := by
  ext q
  rcases q with ⟨q1,q2⟩
  rw [mem_image]
  constructor
  · intro hq
    obtain ⟨⟨hquad,he⟩,c1,c2,c3⟩ := mem_octs.mp hq
    rw [slice_quads V] at hquad
    obtain ⟨t,ht,et⟩ := mem_image.mp hquad
    rw [slice_image V] at he
    obtain ⟨e,he',ee⟩ := mem_image.mp he
    subst et
    subst ee
    refine ⟨(t,e),mem_octs.mpr ⟨⟨ht,he'⟩,?_,?_,?_⟩,rfl⟩
    · show e + (t.2.1 - t.1) ∈ (sliceBox V).sites
      rw [← slice_mem,← slice_shift]
      exact c1
    · show e + (t.2.2 - t.1) ∈ (sliceBox V).sites
      rw [← slice_mem,← slice_shift]
      exact c2
    · show e + (t.2.1 + t.2.2 - t.1 - t.1) ∈ (sliceBox V).sites
      rw [← slice_mem,← slice_far]
      exact c3
  · rintro ⟨⟨t,e⟩,hq,h⟩
    obtain ⟨⟨ht,he⟩,c1,c2,c3⟩ := mem_octs.mp hq
    have h1 : sliceTriple V t = q1 := congrArg Prod.fst h
    have h2 : slicePt V e = q2 := congrArg Prod.snd h
    subst h1
    subst h2
    have hquad : sliceTriple V t ∈ quads V.support := by
      rw [slice_quads V]
      exact mem_image_of_mem _ ht
    refine mem_octs.mpr ⟨⟨hquad,(slice_mem V e).mpr he⟩,?_,?_,?_⟩
    · show slicePt V e + (slicePt V t.2.1 - slicePt V t.1) ∈ V.support
      rw [slice_shift]
      exact (slice_mem V _).mpr c1
    · show slicePt V e + (slicePt V t.2.2 - slicePt V t.1) ∈ V.support
      rw [slice_shift]
      exact (slice_mem V _).mpr c2
    · show slicePt V e + (slicePt V t.2.1 + slicePt V t.2.2 - slicePt V t.1 -
        slicePt V t.1) ∈ V.support
      rw [slice_far]
      exact (slice_mem V _).mpr c3

lemma slice_oct_sum {β : Type} [AddCommMonoid β] (V : Progressions m)
    (G : (Pt m × Pt m × Pt m) × Pt m → β) :
    ∑ q ∈ octs V.support, G q = ∑ q ∈ octs (sliceBox V).sites, G (sliceOct V q) := by
  rw [slice_octs V,sum_image (sliceOct_inj V).injOn]

lemma octTerm_slice (V : Progressions m) (f : Pt m → ℂ)
    (q : (Pt m × Pt m × Pt m) × Pt m) :
    octTerm f (sliceOct V q) = octTerm (fun k => f (slicePt V k)) q := by
  show f (slicePt V q.1.1) * conj (f (slicePt V q.1.2.1)) * conj (f (slicePt V q.1.2.2)) *
      f (slicePt V q.1.2.1 + slicePt V q.1.2.2 - slicePt V q.1.1) *
      (conj (f (slicePt V q.2)) *
        (f (slicePt V q.2 + (slicePt V q.1.2.1 - slicePt V q.1.1)) *
         f (slicePt V q.2 + (slicePt V q.1.2.2 - slicePt V q.1.1)) *
         conj (f (slicePt V q.2 + (slicePt V q.1.2.1 + slicePt V q.1.2.2 -
           slicePt V q.1.1 - slicePt V q.1.1))))) = _
  rw [slice_add,slice_shift,slice_shift,slice_shift]
  rfl

/-- The eighth power of a sum over a product of progressions is at most
`(4^m * size)^4` times the sum over its 3-cubes. -/
theorem slice_eighth_gen (V : Progressions m) (f : Pt m → ℂ) :
    ‖∑ v ∈ V.support, f v‖^8 ≤ ((4:ℝ)^m * (V.support.card : ℝ))^4 *
      (∑ q ∈ octs V.support, octTerm f q).re := by
  have hq : ∑ q ∈ octs V.support, octTerm f q =
      ∑ q ∈ octs (sliceBox V).sites, octTerm (fun k => f (slicePt V k)) q := by
    rw [slice_oct_sum V (octTerm f)]
    exact sum_congr rfl fun q _ => octTerm_slice V f q
  rw [slice_sum V f,hq,← slice_padded V]
  exact box_eighth (sliceBox V) (fun k => f (slicePt V k))

end DX
end FourTerm
