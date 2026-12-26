module

public import FourTermBound.DVApplyDD
public import FourTermBound.DVRowCheck

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

/-- The common denominator test on a whole rational orbit,
with arbitrary integral alternating form. -/
theorem rational_case (G : Law d 1) (hl : 0 ≤ L) (hx : RationalAt L X)
    (ht : RationalAt L (d:=1) (fun y _ => high Z y)) (hz : Quadratic Z) :
    Nonempty (Output J G X Z L) := by
  let R := univ.image (full d).M
  have zero {x : Vec d} (h : x ∈ Signal.nullspace R) : x = 0 := by
    funext i
    exact (full_row i x).symm.trans (h _ (mem_image_of_mem _ (mem_univ i)))
  refine ⟨⟨R,?_,?_,0,X,zero_slow,hx,?_,0,fun y _ => high Z y,zero_slow,ht,pure_zero,?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    intro j
    by_cases h : i = j
    · simpa [full,Matrix.one_apply,h] using one_le_exp hl
    simpa [full,Matrix.one_apply,h] using (exp_pos L).le
  · intro x y _ hy
    rw [zero hy,Law.cross_zero]
    rfl
  · intro y
    simp
  · refine ⟨fun _ => ?_,funext fun _ => ?_,fun y => funext fun _ => ?_⟩
    · simpa only [sub_sub_cancel] using quad_diff hz (high.remainder hz).quadratic
    · simp only [high,neg_zero,Pi.zero_apply]
      ring
    simp only [high,neg_neg]
    ring
  intro y
  simp only [AddMonoidHom.zero_apply,sub_zero,sub_self,correction,zero_add,
    Signal.cross_reverse G 0,Law.cross_zero,neg_zero,add_zero,Pi.zero_apply]

open DG
lemma tracked_exact {F : Test d k} (T : QuadSeries n)
    (R : Rule (DI.Sample.Path n J.n)) (w : Pt n → ℝ) (E : DJ.Expansion F (b^2))
    (h : ∀ x, realInput w x = T.approx x) :
    T.Tracks J R w F E (b^16) := by
  refine ⟨0,fun P _ => ⟨le_rfl,fun g u _ => ?_⟩,?_⟩
  · simp [probeAverage,Pi.sub_apply,h,cavg]
  simp [Rule.apply]
  positivity

end DD
end FourTerm
