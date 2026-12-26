module

public import FourTermBound.DVModLoadCap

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

lemma plans_at_rank_general (h : Suitable D x (rank p)) (hx : 100 ≤ B p)
    (W : Inverse D) : PrimePlans W (rank p) := by
  intro q e hp he hd
  rcases Nat.eq_zero_or_pos a with ha|ha
  · subst a
    have hh : 0 ≤ fee (rank p) q := le_trans (by positivity) (fee_lower hp _)
    refine ⟨linearPlan W _,?_⟩
    simp only [Plan.weight,linearPlan,Nat.cast_one,one_pow,
      avg.const (cube_nonempty _ (pow_pos hp.pos e)),mul_zero,zero_mul,pow_zero,one_mul]
    exact one_le_exp_iff.mpr hh
  · have hr := h.rank
    unfold Nstar at hr
    have h₁ : a+(d+k) ≤ rank p := by
      have ht : a+(d+k) ≤ (a+(d+k))^2 := le_self_pow₀ (by omega) (by decide)
      omega
    have h₂ := (rank_scale hx).1
    exact (local_motion _ _ _ _ _ _ _ D W q e ha hp he hd h.rank h.good).prime
      h₂ hp ha ((Nat.cast_le.mpr h₁).trans (le_self_pow₀ (by linarith only [h₂]) (by decide)))

namespace System
variable (D : System j s n a d k)

lemma at_step (h : Suitable D x (rank p)) (hx : 100 ≤ B p) (hb : B p ≤ x)
    (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) : D.load i b u v ≤ exp (x^12) := by
  let W := h.good.inverse
  obtain ⟨P,hP⟩ := (plans_at_rank_general h hx W).combine D.M (dvd_refl _)
  obtain ⟨hr,ht⟩ := rank_scale hx
  have hm := (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (D.h:ℝ)^j)).trans
    (tight_amount h (hx.trans hb) hr (ht.trans hb))
  let H := P.transport x (hm.trans (exp_monotone
    (pow_le_pow_right₀ (by linarith only [hx,hb]) (by decide))))
  let F : Pt d → Pt k → ℝ := fun _ _ => 1
  have hf : TestMod D.M F := ⟨fun _ _ => by simp [F],fun _ _ _ _ _ _ => rfl⟩
  change D.conditional i b u v F ≤ _
  rw [W.solve_site i b u v hf,H.average i b u v hf]
  split
  · apply le_trans _ hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply avg.mono
    intro t _
    unfold Transport.localValue
    split
    · simp only [F,mul_one]
      exact pow_le_pow_right₀ (by exact_mod_cast P.pos t : (1:ℝ) ≤ P.g t) (Nat.le_succ _)
    · positivity
  exact (exp_pos _).le

end System
end DQ
end FourTerm
