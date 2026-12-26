module

public import FourTermBound.DVModularSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DQ
variable {j s n a d k p e q r : ℕ} {D : System j s n a d k} {W : Inverse D} {x : ℝ}

attribute [local irreducible] B rank


variable {z : ℝ}

def Branch.mask (R : Branch D) (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) :=
  if R.agree i b u v then R.mass else 0

/-- For the scalar observable no central adjustment is necessary.
Each summand uses only two systems of congruences. -/
structure MomentPlan (D : System j s n a d k) (x : ℝ) where
  α : Type
  Q : Rule α
  branch : α → Branch D
  moment : Q.apply (fun r => (branch r).mass * ((branch r).g:ℝ)) ≤ exp (x^12)
  value : ∀ i b u v, D.load i b u v = Q.apply (fun r => (branch r).mask i b u v)

theorem System.plan (h : Suitable D x (rank p)) (hx : 100 ≤ B p) (hb : B p ≤ x) :
    Nonempty (MomentPlan D x) := by
  let W := h.good.inverse
  obtain ⟨P,hP⟩ := (plans_at_rank_general h hx W).combine D.M (dvd_refl _)
  obtain ⟨hr,ht⟩ := rank_scale hx
  have hm := (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (D.h:ℝ)^j)).trans
    (tight_amount h (hx.trans hb) hr (ht.trans hb))
  let H := P.transport x (hm.trans (exp_monotone
    (pow_le_pow_right₀ (by linarith only [hx,hb]) (by decide))))
  refine ⟨Pt D.m,Rule.uniform (cube D.m D.M) (cube_nonempty _ D.positive),H.branch,?_,?_⟩
  · rw [Rule.uniform_apply]
    simpa only [Plan.weight,pow_succ,← mul_assoc,← avg.mul,Branch.mass,
      Transport.branch,H,Plan.transport] using hm
  intro i b u v
  let F : Pt d → Pt k → ℝ := fun _ _ => 1
  have hf : TestMod D.M F := ⟨fun _ _ => by simp [F],fun _ _ _ _ _ _ => rfl⟩
  change D.conditional i b u v F = _
  rw [Rule.uniform_apply,W.solve_site i b u v hf,H.average i b u v hf]
  have he (t : Pt D.m) : (H.branch t).mask i b u v =
      (H.branch t).reweight i b u v F := by
    simp only [Branch.mask,Branch.reweight,Branch.adjusted,F,mul_one]
  simp_rw [he,H.branch_value]
  rw [avg.split,avg.mul,avg.const (cube_nonempty _ D.positive)]

end DQ
end FourTerm
