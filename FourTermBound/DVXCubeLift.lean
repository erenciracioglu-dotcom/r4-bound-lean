module

public import FourTermBound.DVXCubeEnergy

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

/-- The zero extension at the image of a point within three sides of the
box. There is still no wrap-around, because the moduli are four times the
sides. -/
lemma lift_far (I : Box) (g : Pt I.n → ℂ) {a : Pt I.n}
    (ha : ∀ i, -(3 * (I.H i : ℤ)) < a i ∧ a i < 4 * (I.H i : ℤ)) :
    lift I g (pad I a) = if a ∈ I.sites then g a else 0 := by
  have key : ∀ s ∈ I.sites, pad I s = pad I a → s = a := by
    intro s hs he
    ext i
    apply pad_unique (m := I.H i) (congrFun he i)
    have h1 := ha i
    have h4 := (I.mem _).mp hs i
    omega
  unfold lift
  by_cases hm : a ∈ I.sites
  · simp only [hm,↓reduceIte]
    rw [sum_eq_single a]
    · simp only [↓reduceIte]
    · intro s hs hne
      simp only [show ¬ (pad I s = pad I a) from fun he => hne (key s hs he),↓reduceIte]
    · exact fun h => absurd hm h
  · simp only [hm,↓reduceIte]
    refine sum_eq_zero fun s hs => ?_
    have hne : ¬ (pad I s = pad I a) := fun he => hm (key s hs he ▸ hs)
    simp only [hne,↓reduceIte]

lemma lift_mul (I : Box) (g : Pt I.n → ℂ) (c : Padded I → ℂ) (u : Padded I) :
    lift I g u * c u = lift I (fun a => g a * c (pad I a)) u := by
  unfold lift
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · show g x * c u = g x * c (pad I x)
    rw [hx]
  · rw [zero_mul]

lemma lift_conj (I : Box) (g : Pt I.n → ℂ) (u : Padded I) :
    conj (lift I g u) = lift I (fun a => conj (g a)) u := by
  unfold lift
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · rw [map_zero]

/-- The derivative of a zero extension is the zero extension of a function
on the box. -/
lemma diff_lift (I : Box) (f : Pt I.n → ℂ) (h : Padded I) :
    diff (lift I f) h = lift I (fun a => f a * conj (lift I f (pad I a + h))) := by
  funext u
  exact lift_mul I f (fun v => conj (lift I f (v + h))) u

/-- The parallelogram sum of a derivative of a zero extension, as a sum over
the parallelograms of the box. -/
lemma square_diff_lift (I : Box) (f : Pt I.n → ℂ) (h : Padded I) :
    square (diff (lift I f) h) (fun x => conj (diff (lift I f) h x))
      (fun x => conj (diff (lift I f) h x)) (diff (lift I f) h) =
    ∑ t ∈ quads I.sites,
      (f t.1 * conj (lift I f (pad I t.1 + h))) *
      conj (f t.2.1 * conj (lift I f (pad I t.2.1 + h))) *
      conj (f t.2.2 * conj (lift I f (pad I t.2.2 + h))) *
      (f (t.2.1 + t.2.2 - t.1) *
        conj (lift I f (pad I (t.2.1 + t.2.2 - t.1) + h))) := by
  have e : (fun x => conj (diff (lift I f) h x)) =
      lift I (fun a => conj (f a * conj (lift I f (pad I a + h)))) := by
    funext u
    rw [diff_lift]
    exact lift_conj I _ u
  rw [e,diff_lift]
  exact square_lift I _ _ _ _

end DX
end FourTerm
