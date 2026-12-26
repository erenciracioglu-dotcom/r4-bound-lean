module

public import FourTermBound.DVSeparateProjection
public import FourTermBound.DVPartnerAssemble

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


namespace Cluster
variable {C : Cluster n d k f} (hC : C.Valid G L)
  (D₀ : Division C.M C.X) (V : C.Common G H₀ J L P g₀)

namespace Common

lemma long_edge (s : Sides J N) (hp : 1 ≤ B) (hn : 12*B ≤ log N)
    (i : Fin J.n) : exp (6*B) < edge J i := by
  have h : (N:ℝ) ≤ 2*J.H i := by exact_mod_cast s.half i
  have he : (J.H i:ℝ) = edge J i + (1:ℝ) := by
    have hi : J.H i = edge J i + 1 := by unfold edge; have := J.pos i; omega
    exact_mod_cast hi
  have hu : 5*exp (6*B) ≤ (N:ℝ) := by
    have h₀ := s.nonzero
    refine (mul_le_mul_of_nonneg_right
      (by linarith only [hp,add_one_le_exp (6*B)] : 5 ≤ exp (6*B))
      (exp_pos _).le).trans ?_
    rw [← exp_add,← le_log_iff_exp_le (by positivity)]
    linarith only [hn]
  linarith only [h,he,hu,add_one_le_exp (6*B),hp]

lemma space_sub {M : DK.Frame f} {x y : Vec f}
    (hx : M.space.mem x) (hy : M.space.mem y) : M.space.mem (x-y) := by
  intro i
  simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr ((hx i).trans (hy i).symm)

lemma sum_changes (y : Pt J.n) :
    C.M.space.mem (V.a₁ D₀ y + V.c₁ D₀ y) := by
  rw [show V.a₁ D₀ y + V.c₁ D₀ y =
      complement (C.onSlope P) V.E V.R y - complement C.X D₀.E D₀.R (motion P.1 y) by
        simp only [a₁,c₁,complement,onSlope,AddMonoidHom.sub_apply,
          AddMonoidHom.comp_apply]
        abel]
  exact space_sub (V.fast y) (D₀.mem _)

include hC in
lemma fits (s : Sides J N) (h : L ≤ B) (hp : Cheap D₀ J B P)
    (hn : 12*B ≤ log N) : V.Fits D₀ := by
  have he : Slow J (B+1) (V.a₁ D₀) := hp.slow.sub V.Es le_rfl h
  have hr : RationalAt (B+L) (V.c₁ D₀) := hp.rat.sub V.Rr
  exact separate_projection hC.plane hC.count he hr (V.sum_changes D₀)
    (fun i => (exp_monotone (by linarith only [h,hC.level] :
      B+L+(L+(L+(B+1))) ≤ 6*B)).trans_lt (long_edge s (hC.level.trans h) hn i))

end Common

end Cluster

end DH
end FourTerm
