module

public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n m a d k : ℕ} (D : System j s n a d k)

namespace System

def V : Fin j → Pt D.m := fun i l => (D.L i).l (Sum.inl l)

lemma site_add (r t : Pt D.m) (u : Pt s) (v : Pt n) :
    D.site (r+t) u v = D.site r u v + linear D.V t := by
  ext i
  simp only [site,Line.eval,Fintype.sum_sum_type,args,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,linear,V,mul_add,sum_add_distrib]
  ring

lemma site_mod {r t : Pt D.m} (u : Pt s) (v : Pt n) (h : Matches D.M r t) :
    Matches D.M (D.site r u v) (D.site t u v) :=
  fun i => (D.L i).mod_eval (args_mod h (Matches.same _ _) (Matches.same _ _))

lemma output_mod {r t : Pt D.m} (u : Pt s) (v : Pt n) (h : Matches D.M r t) :
    Matches D.M (D.output r u v) (D.output t u v) :=
  fun i => (D.P i).mod_eval (args_mod h (Matches.same _ _) (Matches.same _ _))

lemma horiz_mod {r t : Pt D.m} (u : Pt s) (v : Pt n) (h : Matches D.M r t) :
    Matches D.M (D.horiz r u v) (D.horiz t u v) :=
  fun i => (D.X i).mod_eval (args_mod h (Matches.same _ _) (Matches.same _ _))

lemma central_mod {r t : Pt D.m} (u : Pt s) (v : Pt n) (h : Matches D.M r t) :
    Matches D.M (D.central r u v) (D.central t u v) :=
  fun i => (D.Z i).mod_eval (args_mod h (Matches.same _ _) (Matches.same _ _))

lemma input_cyclic {f : Pt D.m → ℝ} (hf : Cyclic D.M f) :
    Cyclic (D.M / D.h) (fun r => f (D.base + times D.h r)) := by
  intro x y he
  have hm := he.mul (g:=D.h)
  rw [Nat.mul_div_cancel' D.divides] at hm
  exact hf _ _ ((Matches.same _ _).add hm)

theorem inputs_avg {f : Pt D.m → ℝ} (hf : Cyclic D.M f) :
    avg D.inputs.support f =
      avg (cube D.m D.M) (fun r => f (D.base + times D.h r)) := by
  have ht := Nat.div_pos (Nat.le_of_dvd D.positive D.divides) D.step
  rw [lift_avg ht D.positive (Nat.div_dvd_of_dvd D.divides) (D.input_cyclic hf)]
  rw [← D.inputs.image_point,avg,card_image_of_injective _ D.inputs.inj_point,
    sum_image D.inputs.inj_point.injOn]
  rfl

end System

structure Inverse (D : System j s n a d k) where
  T : Fin D.m → Pt j
  solve : ∀ x, Matches D.M (linear D.V (linear T x)) x

namespace Inverse
variable {D} (W : Inverse D)

def project (i : Pt j) (u : Pt s) (v : Pt n) (r : Pt D.m) :=
  r + linear W.T (i - D.site r u v)

def param (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) :=
  W.project i u v (D.base + times D.h t)

lemma solves (i : Pt j) (u : Pt s) (v : Pt n) (r : Pt D.m) :
    Matches D.M (D.site (W.project i u v r) u v) i := by
  rw [project,System.site_add,match_add_iff]
  exact W.solve _

end Inverse
end DQ
end FourTerm
