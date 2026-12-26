module

public import FourTermBound.DVXIntSubst
public import FourTermBound.DVXStackAction

@[expose] public section

/-!
# The numerators of the right factor are integer polynomials

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). `stack_right` writes the product of an inserted rational vector
with a rational right factor as one rational point. Here its numerators are
shown to be polynomials with integer coefficients in any integer variables
`v` on which the data depend polynomially: the integer vector that is
inserted and the frozen variables are integer affine in `v`, the horizontal
numerator of the old right factor is integer affine, and twice its central
numerator is an integer quadratic polynomial. The horizontal numerator of
the product is then integer affine, and twice the central numerator is an
integer quadratic polynomial; the factor two is moved into the denominator
by `stack_right_doubled`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

variable {N m' d k : ℕ}

lemma frac_scale {D q c : ℕ} (hc : 0 < c) (x : Pt D) :
    DQ.frac (c * q) (DQ.times c x) = DQ.frac q x := by
  have h2 : (c:ℝ) ≠ 0 := by positivity
  funext r
  simp only [DQ.frac,DQ.times,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  exact mul_div_mul_left _ _ h2

/-- A common factor of the denominator and both numerators cancels. -/
lemma pair_scale {q c : ℕ} (hc : 0 < c) (x : Pt d) (z : Pt k) :
    DQ.pair (c * q) (DQ.times c x) (DQ.times c z) = DQ.pair q x z := by
  rw [DQ.pair,DQ.pair,frac_scale hc,frac_scale hc]

lemma merge_intAff {p q : ℕ} {x y : Pt N → Pt d}
    (hx : ∀ i, IntAff (fun v => x v i)) (hy : ∀ i, IntAff (fun v => y v i)) (i : Fin d) :
    IntAff (fun v => Phase.merge p q (x v) (y v) i) := by
  have e : (fun v => Phase.merge p q (x v) (y v) i) =
      fun v => (q:ℤ) * x v i + (p:ℤ) * y v i := by
    funext v
    simp only [Phase.merge,DQ.times,Pi.add_apply]
  rw [e]
  exact ((hx i).smul q).add ((hy i).smul p)

lemma intCross_intQuad (G : Law d k) {x y : Pt N → Pt d}
    (hx : ∀ i, IntAff (fun v => x v i)) (hy : ∀ i, IntAff (fun v => y v i)) (j : Fin k) :
    IntQuad (fun v => DQ.intCross G (x v) (y v) j) := by
  have e : (fun v => DQ.intCross G (x v) (y v) j) =
      fun v => ∑ i ∈ Finset.univ, ∑ r ∈ Finset.univ, G.Ω j i r * (x v i * y v r) := by
    funext v
    simp only [DQ.intCross]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
  rw [e]
  exact IntQuad.sum Finset.univ _ fun i _ => IntQuad.sum Finset.univ _ fun r _ =>
    (IntQuad.mul (hx i) (hy r)).smul (G.Ω j i r)

lemma stackInt_intAff {z : Pt N → Pt m'} (hz : ∀ t, IntAff (fun v => z v t))
    (t : Fin (m' + 1)) : IntAff (fun v => stackInt (z v) t) := by
  cases t using Fin.cases with
  | zero => simpa [stackInt] using IntAff.const (n:=N) 1
  | succ s => simpa [stackInt] using hz s

/-- The central part of the integer evaluation of a stacked vector is an
integer quadratic polynomial when the vector and the frozen variables are
integer affine. -/
lemma evInt_central_intQuad {z : Pt N → Pt m'} {nn : Pt N → Pt (d + k * (m' + 1))}
    (hz : ∀ t, IntAff (fun v => z v t)) (hn : ∀ i, IntAff (fun v => nn v i)) (i : Fin k) :
    IntQuad (fun v => evInt (z v) (nn v) (Fin.natAdd d i)) := by
  have e : (fun v => evInt (z v) (nn v) (Fin.natAdd d i)) =
      fun v => ∑ t ∈ Finset.univ,
        stackInt (z v) t * nn v (Fin.natAdd d (finProdFinEquiv (i,t))) := by
    funext v
    simp only [evInt,Fin.append_right]
  rw [e]
  exact IntQuad.sum Finset.univ _ fun t _ => IntQuad.mul (stackInt_intAff hz t) (hn _)

/-- An additive integer map applied to an integer affine vector. -/
lemma action_intAff {m₀ : ℕ} (φ : Pt m₀ →+ Pt d) {nn : Pt N → Pt m₀}
    (hn : ∀ i, IntAff (fun v => nn v i)) (i : Fin d) : IntAff (fun v => φ (nn v) i) := by
  have h0 : IntAff (fun y : Pt m₀ => φ y i) :=
    IntAff.of_hom ((Pi.evalAddMonoidHom (fun _ : Fin d => ℤ) i).comp φ)
  exact IntAff.comp h0 hn

/-- The doubled numerators of the right factor of `stack_right` are integer
polynomials: affine in the horizontal part, quadratic in the central part. -/
theorem right_numerators (G : Law d k) (φ : Pt (d + k * (m' + 1)) →+ Pt d) (Q' q₁ : ℕ)
    {z : Pt N → Pt m'} {nn : Pt N → Pt (d + k * (m' + 1))} {U : Pt N → Pt d}
    {Vv : Pt N → Pt k}
    (hz : ∀ t, IntAff (fun v => z v t)) (hn : ∀ i, IntAff (fun v => nn v i))
    (hU : ∀ i, IntAff (fun v => U v i)) (hV : ∀ j, IntQuad (fun v => 2 * Vv v j)) :
    (∀ i, IntAff (fun v => DQ.times 2 (Phase.merge Q' q₁ (φ (nn v)) (U v)) i)) ∧
    (∀ j, IntQuad (fun v => DQ.times 2
      (Phase.merge Q' q₁ (fun i => evInt (z v) (nn v) (Fin.natAdd d i)) (Vv v) +
        DQ.intCross G (φ (nn v)) (U v)) j)) := by
  have hX : ∀ i, IntAff (fun v => φ (nn v) i) := fun i => action_intAff φ hn i
  constructor
  · intro i
    exact (merge_intAff hX hU i).smul ((2:ℕ):ℤ)
  · intro j
    have e : (fun v => DQ.times 2
        (Phase.merge Q' q₁ (fun i => evInt (z v) (nn v) (Fin.natAdd d i)) (Vv v) +
          DQ.intCross G (φ (nn v)) (U v)) j) =
        fun v => ((q₁:ℤ) * (2 * evInt (z v) (nn v) (Fin.natAdd d j)) +
          (Q':ℤ) * (2 * Vv v j)) + 2 * DQ.intCross G (φ (nn v)) (U v) j := by
      funext v
      simp only [DQ.times,Phase.merge,Pi.add_apply]
      push_cast
      ring
    rw [e]
    exact ((((evInt_central_intQuad hz hn j).smul 2).smul q₁).add ((hV j).smul Q')).add
      ((intCross_intQuad G hX hU j).smul 2)

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

/-- `stack_right` with the numerators doubled and the factor two in the
denominator. -/
theorem stack_right_doubled {L : ℝ} (hk : DH.Param K₀ L) (z : Pt m')
    (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (C₀ : Phase.IntegralAction (stackInsertion (0 : Pt m') q hi)) {Q' q₁ : ℕ}
    (hQ : 0 < Q') (hq : 0 < q₁) (y : Pt (d + k * (m' + 1))) (U : Pt d) (Vv : Pt k) :
    F.G.prod ((stackInsertion z q hi).J (DQ.frac Q' y)) (DQ.pair q₁ U Vv) =
      DQ.pair (2 * (Q' * q₁)) (DQ.times 2 (Phase.merge Q' q₁ (C₀.X y) U))
        (DQ.times 2 (Phase.merge Q' q₁ (fun i => evInt z y (Fin.natAdd d i)) Vv +
          DQ.intCross F.G (C₀.X y) U)) :=
  (stack_right hk z hi C₀ hQ hq y U Vv).trans (pair_scale (by norm_num) _ _).symm

end DX
end FourTerm
