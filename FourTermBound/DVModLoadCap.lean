module

public import FourTermBound.DVTightFee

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

namespace System
variable (D : System j s n a d k)

/-- The density in DR (2) with an arbitrary scalar observable on the modular labels. -/
def filterMean (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) (G : Pt D.m → ℝ) :=
  (D.M:ℝ)^(j+a) * avg D.inputs.support fun r =>
    if Matches D.M (D.site r u v) i ∧ Matches D.M (D.output r u v) b then G r else 0

def load (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) :=
  D.filterMean i b u v (fun _ => 1)

lemma load_cap (h : Suitable D (B p) (rank p)) (hx : 100 ≤ B p)
    (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) : D.load i b u v ≤ exp (B p^12) := by
  let W := h.good.inverse
  obtain ⟨P,hP⟩ := (plans_at_rank h hx W).combine D.M (dvd_refl _)
  obtain ⟨hr,hb⟩ := rank_scale hx
  have hm := (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ (D.h:ℝ)^j)).trans
    (tight_amount h hx hr hb)
  let H := P.transport (B p) (hm.trans (exp_monotone
    (pow_le_pow_right₀ (by linarith only [hx]) (by decide))))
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

lemma filter_close (h : Suitable D (B p) (rank p)) (hx : 100 ≤ B p)
    (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n) {G H : Pt D.m → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hc : ∀ t ∈ D.inputs.support, |G t - H t| ≤ ε) :
    |D.filterMean i b u v G - D.filterMean i b u v H| ≤ exp (B p^12) * ε := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (D.load_cap h hx i b u v) hε)
  rw [load,filterMean,filterMean,filterMean,← mul_sub,abs_mul,abs_of_nonneg (by positivity),
    ← avg.sub,mul_assoc,← avg.mul_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro r hr
  split
  · simpa only [one_mul] using hc r hr
  · simp

end System
end DQ
end FourTerm
