module

public import FourTermBound.DVModShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k r C : ℕ} {D : System j s n a d k} {W : Inverse D} {x : ℝ}

theorem Transport.expand (H : Transport W x) : Expansion D x := by
  refine ⟨Pt D.m,Rule.uniform (cube D.m D.M) (cube_nonempty _ D.positive),H.branch,?_,?_⟩
  · rw [Rule.uniform_apply]
    exact H.moment
  intro i b u v F hf
  rw [Rule.uniform_apply,W.solve_site i b u v hf,H.average i b u v hf]
  apply Eq.symm
  apply Eq.trans (avg.congr (fun t _ => H.branch_value t i b u v F))
  rw [avg.split,avg.mul,avg.const (cube_nonempty _ D.positive)]

lemma Suitable.h_bound (h : Suitable D x r) (hx : 100 ≤ x) :
    (D.h:ℝ)^j ≤ exp (x^150) := by
  have hp : 1 ≤ (D.h:ℝ) := by exact_mod_cast D.step
  have hh := log_nonneg hp
  have hn : (j:ℝ)+log D.h ≤ x^3 := by
    linarith only [h.count,Nat.cast_nonneg (α:=ℝ) D.m,Nat.cast_nonneg (α:=ℝ) a,
      Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) (n+s)]
  rw [← log_le_iff_le_exp (by positivity : 0 < (D.h:ℝ)^j),log_pow]
  apply (mul_le_mul (by linarith only [hh,hn] : (j:ℝ) ≤ x^3)
    (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) j] : log D.h ≤ x^3) hh (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hx]) (by decide)

theorem linear_case {D : System j s n 0 d k} (h : Suitable D x r) (hx : 100 ≤ x) :
    Expansion D x := by
  let W := h.good.inverse
  suffices hT : Nonempty (Transport W x) from hT.some.expand
  refine ⟨⟨fun _ => 1,0,fun _ => Nat.one_pos,fun _ => one_dvd _,?_,?_⟩⟩
  · simp only [pow_zero,Nat.cast_one,mul_one,avg.const (cube_nonempty _ D.positive)]
    exact h.h_bound hx
  intro i u v y φ _
  apply avg.congr
  intro t _
  have he : times 1 y = 0 := Subsingleton.elim _ _
  have hl : linear (0 : Fin k → Pt 0) (0 : Pt 0) = 0 := by
    ext z
    simp [Smoothing.linear]
  rw [he,add_zero,hl,add_zero]

/-- Only the quadratic-output case needs the local translation argument. -/
def Motion (C : ℕ) : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (W : Inverse D) (x : ℝ),
    0 < a → 100 ≤ x → (C:ℝ) ≤ x → Suitable D x r → Nonempty (Transport W x)

theorem Motion.representation (h : Motion C) : Representation C := by
  intro j s n a d k r D x hx hc hs
  rcases Nat.eq_zero_or_pos a with he|ha
  · subst a
    exact linear_case hs hx
  exact (h _ _ _ _ _ _ _ D hs.good.inverse x ha hx hc hs).some.expand

end DQ
end FourTerm
