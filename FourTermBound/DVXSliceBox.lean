module

public import FourTermBound.DVXSquareEnergy
public import FourTermBound.DVXAffineAtom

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

variable {m : ℕ}

/-- The box of indices of a product of progressions. -/
abbrev sliceBox (V : Progressions m) : Box := ⟨m,V.len,V.nonempty⟩

/-- The point of a product of progressions with a given index. -/
def slicePt (V : Progressions m) (k : Pt m) : Pt m := fun i => V.base i + V.step * k i

instance slice_ne (V : Progressions m) (i : Fin m) : NeZero (4 * V.len i) :=
  NeZero.mk (Nat.mul_pos (by decide) (V.nonempty i)).ne'

lemma slice_inj (V : Progressions m) : Function.Injective (slicePt V) := by
  intro k k' h
  have hs : (V.step:ℤ) ≠ 0 := by exact_mod_cast V.positive.ne'
  funext i
  have h' := congrFun h i
  simp only [slicePt] at h'
  exact mul_left_cancel₀ hs (add_left_cancel h')

lemma slice_mem (V : Progressions m) (k : Pt m) :
    slicePt V k ∈ V.support ↔ k ∈ (sliceBox V).sites := by
  have hs : (V.step:ℤ) ≠ 0 := by exact_mod_cast V.positive.ne'
  rw [V.mem_support,Box.mem]
  refine forall_congr' fun i => ?_
  unfold Progressions.axis
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hjk : j = k i := mul_left_cancel₀ hs (add_left_cancel he)
    rw [← hjk]
    exact mem_Ico.mp hj
  · intro h
    exact ⟨k i,mem_Ico.mpr h,rfl⟩

lemma slice_image (V : Progressions m) :
    V.support = (sliceBox V).sites.image (slicePt V) := by
  ext v
  rw [mem_image]
  constructor
  · intro hv
    have h := (V.mem_support v).mp hv
    unfold Progressions.axis at h
    choose k hk he using fun i => mem_image.mp (h i)
    have hv' : slicePt V k = v := funext he
    exact ⟨k,((sliceBox V).mem k).mpr fun i => mem_Ico.mp (hk i),hv'⟩
  · rintro ⟨k,hk,rfl⟩
    exact (slice_mem V k).mpr hk

lemma slice_card (V : Progressions m) : V.support.card = (sliceBox V).sites.card := by
  rw [slice_image V,card_image_of_injective _ (slice_inj V)]

lemma slice_add (V : Progressions m) (x y z : Pt m) :
    slicePt V y + slicePt V z - slicePt V x = slicePt V (y + z - x) := by
  funext i
  simp only [slicePt,Pi.add_apply,Pi.sub_apply]
  ring

/-- The three corners of a parallelogram, by index. -/
def sliceTriple (V : Progressions m) (t : Pt m × Pt m × Pt m) : Pt m × Pt m × Pt m :=
  (slicePt V t.1,slicePt V t.2.1,slicePt V t.2.2)

lemma triple_inj (V : Progressions m) : Function.Injective (sliceTriple V) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simp only [sliceTriple,Prod.mk.injEq] at h
  rw [slice_inj V h.1,slice_inj V h.2.1,slice_inj V h.2.2]

/-- The parallelograms of a product of progressions are the images of the
parallelograms of its box of indices. -/
lemma slice_quads (V : Progressions m) :
    quads V.support = (quads (sliceBox V).sites).image (sliceTriple V) := by
  ext t
  rw [mem_image]
  constructor
  · intro ht
    obtain ⟨⟨h0,h1,h2⟩,h3⟩ := mem_quads.mp ht
    rw [slice_image V] at h0 h1 h2
    obtain ⟨x,hx,ex⟩ := mem_image.mp h0
    obtain ⟨y,hy,ey⟩ := mem_image.mp h1
    obtain ⟨z,hz,ez⟩ := mem_image.mp h2
    refine ⟨(x,y,z),mem_quads.mpr ⟨⟨hx,hy,hz⟩,?_⟩,Prod.ext ex (Prod.ext ey ez)⟩
    show y + z - x ∈ (sliceBox V).sites
    rw [← slice_mem,← slice_add,ex,ey,ez]
    exact h3
  · rintro ⟨⟨x,y,z⟩,ht,rfl⟩
    obtain ⟨⟨hx,hy,hz⟩,h3⟩ := mem_quads.mp ht
    refine mem_quads.mpr
      ⟨⟨(slice_mem V x).mpr hx,(slice_mem V y).mpr hy,(slice_mem V z).mpr hz⟩,?_⟩
    show slicePt V y + slicePt V z - slicePt V x ∈ V.support
    rw [slice_add]
    exact (slice_mem V _).mpr h3

lemma slice_sum {β : Type} [AddCommMonoid β] (V : Progressions m) (f : Pt m → β) :
    ∑ v ∈ V.support, f v = ∑ k ∈ (sliceBox V).sites, f (slicePt V k) := by
  rw [slice_image V,sum_image (slice_inj V).injOn]

lemma slice_quad_sum {β : Type} [AddCommMonoid β] (V : Progressions m)
    (G : Pt m × Pt m × Pt m → β) :
    ∑ t ∈ quads V.support, G t = ∑ t ∈ quads (sliceBox V).sites, G (sliceTriple V t) := by
  rw [slice_quads V,sum_image (triple_inj V).injOn]

lemma slice_padded (V : Progressions m) :
    (Fintype.card (Padded (sliceBox V)) : ℝ) = 4^m * (V.support.card : ℝ) := by
  have h1 : Fintype.card (Padded (sliceBox V)) = ∏ i : Fin m, 4 * V.len i :=
    padded_card (sliceBox V)
  have h2 : (sliceBox V).sites.card = ∏ i : Fin m, V.len i := Box.card (sliceBox V)
  rw [slice_card V,h1,h2,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- The fourth power of a sum over a product of progressions is at most
`4^m` times its size times the parallelogram sum with two conjugated corners. -/
theorem slice_fourth_gen (V : Progressions m) (f : Pt m → ℂ) :
    ‖∑ v ∈ V.support, f v‖^4 ≤ (4:ℝ)^m * (V.support.card : ℝ) *
      (∑ t ∈ quads V.support,
        f t.1 * conj (f t.2.1) * conj (f t.2.2) * f (t.2.1 + t.2.2 - t.1)).re := by
  have hq : ∑ t ∈ quads V.support,
        f t.1 * conj (f t.2.1) * conj (f t.2.2) * f (t.2.1 + t.2.2 - t.1) =
      ∑ t ∈ quads (sliceBox V).sites, f (slicePt V t.1) * conj (f (slicePt V t.2.1)) *
        conj (f (slicePt V t.2.2)) * f (slicePt V (t.2.1 + t.2.2 - t.1)) := by
    rw [slice_quad_sum V
      (fun t => f t.1 * conj (f t.2.1) * conj (f t.2.2) * f (t.2.1 + t.2.2 - t.1))]
    refine sum_congr rfl fun t _ => ?_
    show f (slicePt V t.1) * conj (f (slicePt V t.2.1)) * conj (f (slicePt V t.2.2)) *
      f (slicePt V t.2.1 + slicePt V t.2.2 - slicePt V t.1) = _
    rw [slice_add]
  rw [slice_sum V f,hq,← slice_padded V]
  exact box_fourth (sliceBox V) (fun k => f (slicePt V k))

lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma wave_quad (u v w : ℝ) :
    wave u * conj (wave v) * conj (wave w) * wave (v + w - u) = 1 := by
  rw [← wave.neg,← wave.neg,← wave.add,← wave.add,← wave.add]
  have h0 : u + -v + -w + (v + w - u) = 0 := by ring
  rw [h0]
  exact wave_zero

/-- An exponential phase cancels on every parallelogram. -/
lemma Phase.quad {n : ℕ} {χ : Pt n → ℂ} (h : Phase n χ) (a b c : Pt n) :
    χ a * conj (χ b) * conj (χ c) * χ (b + c - a) = 1 := by
  obtain ⟨θ,hθ⟩ := h
  have hl : ∑ i, θ i * (((b + c - a) i : ℤ) : ℝ) =
      (∑ i, θ i * (b i : ℝ)) + (∑ i, θ i * (c i : ℝ)) - ∑ i, θ i * (a i : ℝ) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
    ring
  rw [hθ a,hθ b,hθ c,hθ (b + c - a),hl]
  exact wave_quad _ _ _

lemma phase_quad_term (F : Pt m → ℝ) {χ : Pt m → ℂ} (hχ : Phase m χ) (a b c : Pt m) :
    ((F a : ℂ) * χ a) * conj ((F b : ℂ) * χ b) * conj ((F c : ℂ) * χ c) *
      ((F (b + c - a) : ℂ) * χ (b + c - a)) =
      ((F a * F b * F c * F (b + c - a) : ℝ) : ℂ) := by
  have hq := hχ.quad a b c
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  linear_combination ((F a : ℂ) * (F b : ℂ) * (F c : ℂ) * (F (b + c - a) : ℂ)) * hq

/-- For a real function twisted by an exponential phase the phase drops out
of the parallelogram sum. -/
theorem slice_fourth_sum (V : Progressions m) (F : Pt m → ℝ) {χ : Pt m → ℂ}
    (hχ : Phase m χ) :
    ‖∑ v ∈ V.support, (F v : ℂ) * χ v‖^4 ≤ (4:ℝ)^m * (V.support.card : ℝ) *
      ∑ t ∈ quads V.support, F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1) := by
  have h := slice_fourth_gen V (fun v => (F v : ℂ) * χ v)
  have hs : ∑ t ∈ quads V.support, ((F t.1 : ℂ) * χ t.1) * conj ((F t.2.1 : ℂ) * χ t.2.1) *
      conj ((F t.2.2 : ℂ) * χ t.2.2) *
        ((F (t.2.1 + t.2.2 - t.1) : ℂ) * χ (t.2.1 + t.2.2 - t.1)) =
      ((∑ t ∈ quads V.support,
        F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun t _ => phase_quad_term F hχ t.1 t.2.1 t.2.2
  have hr : (∑ t ∈ quads V.support, ((F t.1 : ℂ) * χ t.1) * conj ((F t.2.1 : ℂ) * χ t.2.1) *
      conj ((F t.2.2 : ℂ) * χ t.2.2) *
        ((F (t.2.1 + t.2.2 - t.1) : ℂ) * χ (t.2.1 + t.2.2 - t.1))).re =
      ∑ t ∈ quads V.support, F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1) := by
    rw [hs,Complex.ofReal_re]
  exact h.trans_eq (congrArg (fun r => (4:ℝ)^m * (V.support.card : ℝ) * r) hr)

end DX
end FourTerm
