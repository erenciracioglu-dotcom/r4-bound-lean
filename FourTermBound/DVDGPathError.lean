module

public import FourTermBound.DVDGSlopes
public import FourTermBound.DVDGAmbient
public import FourTermBound.DVDGTwoPairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

namespace Axes
variable (A B : Axes m) (V : Progressions m)

variable {P : DI.Sample.Path I.n m} {F : Padded I → ℂ}

def error (I : Box) (F : Padded I → ℂ) (P : DI.Sample.Path I.n m) :=
  avg V.box.sites fun x => rectangle (A.window V) (B.window V)
    (shift I V.step (A.gather P.1)) (shift I V.step (B.gather P.1))
    F (pad I (site P (V.point (A.base B x))))

lemma error_nn (I : Box) (F : Padded I → ℂ) (P : DI.Sample.Path I.n m) :
    0 ≤ A.error B V I F P :=
  avg.nonneg fun _ _ => avg.nonneg fun _ _ => avg.nonneg fun _ _ => norm_nonneg _

lemma affine_pair {a : Pt m → ℝ} (ha : Affine a) (x : Pt m) :
    ∃ (p q : Pair → ℝ), ∀ z w, a (V.point (A.base B x + A.inc z + B.inc w)) = p z + q w := by
  obtain ⟨c,r,hr⟩ := ha.substitute V.affine
  refine ⟨fun z => form c r (A.base B x + A.inc z),fun w => form 0 r (B.inc w),fun z w => ?_⟩
  have he := congrFun hr (A.base B x + A.inc z + B.inc w)
  refine he.trans ?_
  simp only [form,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,zero_add,add_assoc]

lemma probe_bound (h : A.Separate B) (P : DI.Sample.Path I.n m)
    {a : Pt m → ℝ} (ha : Affine a) :
    ‖probe V (F ∘ pad I) P a‖^2 ≤ A.error B V I F P := by
  rw [probe,V.average,A.pair_average B V h]
  apply (second_c V.box.present _).trans
  apply avg.mono
  intro x _
  obtain ⟨p,q,he⟩ := A.affine_pair B V ha x
  let e := pad I (site P (V.point (A.base B x)))
  let u := shift I V.step (A.gather P.1)
  let v := shift I V.step (B.gather P.1)
  apply le_trans _ (split_test (A.window_pos V) (B.window V) u v F e
    (fun z => wave (p z)) (fun w => wave (q w))
    (fun _ _ => wave.norm _) (fun _ _ => wave.norm _))
  apply le_of_eq
  congr 2
  apply cavg.congr
  intro z _
  rw [← cavg.mul]
  apply cavg.congr
  intro w _
  rw [Function.comp_apply,site_split,he,wave.add,mul_left_comm]

lemma residual_bound {A B : Axes J.n} {V : Progressions J.n}
    (h : A.Separate B) (hr : Ranges I J N U b) (hv : DI.Slice R J V)
    {f : Pt I.n → ℂ} (hf : BoundedInput I f) (ε : ℝ)
    {P : DI.Sample.Path I.n J.n} (hP : P ∈ (rule I J.n U).nodes) :
    (truncation I f ε).Covers V f P (√(A.error B V I (rest I f ε) P)) := by
  intro a ha
  have he : probe V (f - (truncation I f ε).approx) P a =
      probe V (rest I f ε ∘ pad I) P a := by
    apply cavg.congr
    intro y hy
    rw [rest_site hr hf ε hP (hv.subset hy)]
    rfl
  rw [he]
  exact Real.le_sqrt_of_sq_le (probe_bound A B V h P ha)

end Axes

end DG
end FourTerm
