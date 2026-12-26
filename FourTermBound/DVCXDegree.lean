module

public import FourTermBound.DVCXNormal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Fin m → Vec m → ℝ} {p : Fin m → Vec m → ℝ} {z u : ℝ}

namespace Projection
variable (S : Projection G p z)

def degree (n : ℕ) := 1+(1+n*2)

lemma c_smooth (j : ι) : ContDiff ℝ 1 (S.c j) :=
  (S.bpoly j).1.div S.dpoly.1 (fun x => (S.dpos x).ne')

def num (k : Fin m) (x : Vec m) := p k x * S.d x - ∑ j, G j k x * S.b j x

lemma num_poly (k : Fin m) : LinePoly (S.num k) (1+Fintype.card ι*2) :=
  ((S.target k).mul S.dpoly).sub (LinePoly.sum fun j => (S.affine j k).mul (S.bpoly j))

lemma num_mul (k : Fin m) (x : Vec m) : S.num k x = S.w k x * S.d x := by
  unfold num w c
  rw [sub_mul,sum_mul]
  simp_rw [mul_assoc,div_mul_cancel₀ _ (S.dpos x).ne']

lemma w_ratio (k : Fin m) : Ratio (S.w k) (degree (Fintype.card ι)) := by
  refine ⟨_,_,(S.num_poly k).inc (by unfold degree; omega),S.dpoly.inc (by unfold degree; omega),
    fun x => (S.dpos x).ne',fun x => ?_⟩
  rw [S.num_mul,mul_div_cancel_right₀ _ (S.dpos x).ne']

lemma q_cont : Continuous S.q :=
  continuous_finsetSum _ fun k _ => (S.target k).1.continuous.mul (S.w_ratio k).smooth.continuous

lemma v_ratio (hu : 0 < u) (k : Fin m) : Ratio (S.v u k) (degree (Fintype.card ι)) := by
  let D (x : Vec m) := u^2*S.d x + ∑ j, p j x * S.num j x
  have hp : LinePoly D (degree (Fintype.card ι)) :=
    ((S.dpoly.cmul (u^2)).inc (by unfold degree; omega)).add
      (LinePoly.sum fun j => (S.target j).mul (S.num_poly j))
  have he (x : Vec m) : D x = (u^2 + S.q x)*S.d x := by
    simp only [D,S.num_mul,q,add_mul,sum_mul,mul_assoc]
  refine ⟨_,_,(S.num_poly k).inc (by unfold degree; omega),hp,fun x => ?_,fun x => ?_⟩
  · rw [he]
    have := S.dpos x
    have := S.q_nonneg x
    positivity
  rw [he,S.num_mul,mul_div_mul_right _ _ (S.dpos x).ne']
  rfl

end Projection
end CX
end FourTerm
