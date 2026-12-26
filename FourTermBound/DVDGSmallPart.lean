module

public import FourTermBound.DVDGGlobal
public import FourTermBound.DVDGRoot
public import FourTermBound.DVDGCubePrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

variable {E : Padded I → ℂ} {V : DI.Sample.Path I.n J.n} {v : Pt I.n → ℝ}
  {e : DI.Sample.Path I.n J.n → ℝ} {T : Vec d → ℂ} {u : Pt k}

def traceError (J : Box) (E : Padded I → ℂ) (V : DI.Sample.Path I.n J.n) :=
  avg J.sites fun y => ‖E (pad I (site V y))‖

lemma trace_mean (J : Box) (E : Padded I → ℂ) (U : Fin I.n → ℕ) :
    (rule I J.n U).apply (traceError J E) ≤
      (4:ℝ)^I.n * avg univ (fun x => ‖E x‖) := by
  rw [path_avg]
  apply avg.bound ⟨_,stopped _ _⟩
  intro Z _
  unfold traceError
  rw [avg.commute]
  apply avg.bound J.present
  intro y _
  exact root_bound I (fun x => ‖E x‖) (fun _ => norm_nonneg _) (motion Z y)

lemma trace_fee (hb : 100 ≤ b) (hd : (n:ℝ) ≤ b) :
    exp (b^18) * exp (-(b^19)) + (4:ℝ)^n * exp (-(b^17)) ≤ exp (-(b^16)) := by
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 4) (by linarith only [add_one_le_exp 3] : 4 ≤ exp 3) n)
    (exp_pos (-(b^17))).le)).trans
  rw [← exp_nat_mul,← exp_add,← exp_add]
  have h₁ : b ≤ b^16 := le_self_pow₀ (by linarith only [hb]) (by decide)
  apply two_terms <;> linarith only [hb,hd,h₁,Cubes.gap hb (by decide : 16 < 17),
    Cubes.gap hb (by decide : 17 < 18),Cubes.gap hb (by decide : 18 < 19)]

lemma sum_error (hr : Ranges I J N U b)
    (hh : (rule I J.n U).apply e ≤ exp (-(b^19)))
    (he : avg univ (fun x => ‖E x‖) ≤ exp (-(b^17))) :
    (rule I J.n U).apply (fun P => exp (b^18) * e P + traceError J E P) ≤ exp (-(b^16)) := by
  have ht := (trace_mean J E U).trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left hh
    (exp_pos (b^18)).le) ht).trans (trace_fee hr.large hr.dim_bound))
  simp only [path_avg,avg.add,avg.mul]
  exact le_rfl

end DG
end FourTerm
