module

public import FourTermBound.DVXRightActual
public import FourTermBound.DVXWindowAgree

@[expose] public section

/-!
# The ingredients of the right factor as integer polynomials

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). Three ingredients enter the right factor of the reassembled
product of a window. The numerators of Astra's rational part of an orbit:
the horizontal one is integer affine and twice the central one is an
integer quadratic polynomial, because the orbit is a real polynomial of
degree one and two. The rational parts of the agreement of the pivot rows
(`agreeN` of the window): over the common denominator their numerators are
integer affine in the index variables (`agreeNum`). And the pivot inverse
of such a rational vector: a rational vector whose numerators are again
integer affine (`inverse_agree`, `numerator_intAff`).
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

variable {m m' d k N M : ℕ}

section rational
variable {q : ℕ} {r₀ : Orbit m d k}

/-- The horizontal numerators of the rational part of an orbit are integer
affine. -/
lemma rational_U_intAff (hq : 0 < q) (R : DH.RationalPart q r₀) (i : Fin d) :
    IntAff (fun v => R.U v i) := by
  obtain ⟨b,a,ha⟩ := r₀.aff i
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hX : ∀ y, r₀.X y i = (R.U y i : ℝ) / q := fun y =>
    congrArg (fun p : Vec d × Vec k => p.1 i) (R.eval y)
  refine intAff_of_real (c := q * b) (a := fun j => q * a j) fun x => ?_
  have h2 : (R.U x i : ℝ) = r₀.X x i * q := by
    rw [hX x]
    exact (div_mul_cancel₀ _ hq').symm
  have h3 : r₀.X x i = b + ∑ j, a j * (x j : ℝ) := congrFun ha x
  have e : ∑ j, (q:ℝ) * a j * (x j : ℝ) = (∑ j, a j * (x j : ℝ)) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  show (R.U x i : ℝ) = q * b + ∑ j, (q:ℝ) * a j * (x j : ℝ)
  rw [h2,h3,e]
  ring

/-- Twice the central numerators of the rational part of an orbit are
integer quadratic polynomials. -/
lemma rational_V_intQuad (hq : 0 < q) (R : DH.RationalPart q r₀) (j : Fin k) :
    IntQuad (fun v => 2 * R.V v j) := by
  obtain ⟨Q,hQ⟩ := r₀.quad j
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hZ : ∀ y, r₀.Z y j = (R.V y j : ℝ) / q := fun y =>
    congrArg (fun p : Vec d × Vec k => p.2 j) (R.eval y)
  refine intQuad_of_real (f := fun v => R.V v j)
    ⟨q * Q.c,fun i => q * Q.l i,fun i l => q * Q.q i l⟩ fun x => ?_
  have h2 : (R.V x j : ℝ) = r₀.Z x j * q := by
    rw [hZ x]
    exact (div_mul_cancel₀ _ hq').symm
  have h3 : r₀.Z x j = Q.eval x := (hQ x).symm
  have e1 : ∑ i, (q:ℝ) * Q.l i * (x i : ℝ) = (∑ i, Q.l i * (x i : ℝ)) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ l, (q:ℝ) * Q.q i l * (x i : ℝ) * (x l : ℝ) =
      (∑ i, ∑ l, Q.q i l * (x i : ℝ) * (x l : ℝ)) * q := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  show (R.V x j : ℝ) = q * Q.c + ∑ i, (q:ℝ) * Q.l i * (x i : ℝ) +
    ∑ i, ∑ l, (q:ℝ) * Q.q i l * (x i : ℝ) * (x l : ℝ)
  rw [h2,h3,e1,e2]
  unfold Quad.eval
  ring

end rational

/-- The kept part of the index variables. -/
def keptPart (x : Pt (m + m')) : Pt m := fun l => x (Fin.castAdd m' l)

/-- The frozen part of the index variables. -/
def frozenPart (x : Pt (m + m')) : Pt m' := fun t => x (Fin.natAdd m t)

lemma keptPart_index (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) :
    keptPart (indexVar V σ y) = keptIndex V σ y := by
  funext l
  simp only [keptPart,indexVar,Fin.append_left]

lemma frozenPart_index (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) :
    frozenPart (indexVar V σ y) = frozenOffset V σ y := by
  funext t
  simp only [frozenPart,indexVar,Fin.append_right]

lemma keptPart_intAff (l : Fin m) : IntAff (fun x : Pt (m + m') => keptPart x l) :=
  IntAff.coord (Fin.castAdd m' l)

lemma frozenPart_intAff (t : Fin m') : IntAff (fun x : Pt (m + m') => frozenPart x t) :=
  IntAff.coord (Fin.natAdd m t)

/-- `intPart` as an integer. -/
def intPartZ (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') : ℤ := ⌊α⌋ + ∑ t, ⌊β t⌋ * zo t

lemma intPartZ_cast (α : ℝ) (β : Fin m' → ℝ) (zo : Pt m') :
    ((intPartZ α β zo : ℤ) : ℝ) = intPart α β zo := by
  simp only [intPartZ,intPart,Int.cast_add,Int.cast_sum,Int.cast_mul]

lemma intPartZ_intAff (α : ℝ) (β : Fin m' → ℝ) {z : Pt N → Pt m'}
    (hz : ∀ t, IntAff (fun v => z v t)) : IntAff (fun v => intPartZ α β (z v)) := by
  have e : (fun v => intPartZ α β (z v)) =
      fun v => ⌊α⌋ + ∑ t ∈ Finset.univ, ⌊β t⌋ * z v t := rfl
  rw [e]
  exact (IntAff.const _).add (IntAff.sum Finset.univ _ fun t _ => (hz t).smul _)

section agree
variable {J : Box} {Ls : ℝ} {g : Fin M → Pt J.n → ℝ}

/-- The numerators, over the common denominator, of the rational parts of
the agreement of the pivot rows. -/
def agreeNum (R : ∀ j, Phase.Parts J Ls (g j)) (α : Fin M → ℝ) (β : Fin M → Fin m' → ℝ)
    (x : Pt (J.n + m')) : Pt M :=
  fun j => Phase.terms R (keptPart x) j +
    (Phase.commonQ R : ℤ) * intPartZ (α j) (β j) (frozenPart x)

lemma agreeNum_frac (R : ∀ j, Phase.Parts J Ls (g j)) (α : Fin M → ℝ)
    (β : Fin M → Fin m' → ℝ) (x : Pt (J.n + m')) :
    DQ.frac (Phase.commonQ R) (agreeNum R α β x) =
      fun j => Phase.rational R (keptPart x) j + intPart (α j) (β j) (frozenPart x) := by
  have hp : ((Phase.commonQ R : ℕ) : ℝ) ≠ 0 := by
    have h0 := Phase.common_pos R
    positivity
  funext j
  simp only [DQ.frac,agreeNum,Phase.rational,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    intPartZ_cast]
  rw [add_div,mul_div_cancel_left₀ _ hp]

lemma agreeNum_intAff (R : ∀ j, Phase.Parts J Ls (g j)) (α : Fin M → ℝ)
    (β : Fin M → Fin m' → ℝ) (j : Fin M) :
    IntAff (fun x : Pt (J.n + m') => agreeNum R α β x j) := by
  have h0 : IntAff (fun v : Pt J.n => Phase.terms R v j) :=
    IntAff.of_hom ((Pi.evalAddMonoidHom (fun _ : Fin M => ℤ) j).comp (Phase.terms R))
  have h1 : IntAff (fun x : Pt (J.n + m') => Phase.terms R (keptPart x) j) :=
    IntAff.comp h0 (fun l => keptPart_intAff l)
  have h2 : IntAff (fun x : Pt (J.n + m') => intPartZ (α j) (β j) (frozenPart x)) :=
    intPartZ_intAff (α j) (β j) (fun t => frozenPart_intAff t)
  have e : (fun x : Pt (J.n + m') => agreeNum R α β x j) =
      fun x => Phase.terms R (keptPart x) j +
        (Phase.commonQ R : ℤ) * intPartZ (α j) (β j) (frozenPart x) := rfl
  rw [e]
  exact h1.add (h2.smul _)

/-- The numerators of the pivot inverse of an integer affine vector are
integer affine. -/
lemma numerator_intAff (S : DK.Frame M) {p : Pt N → Pt M}
    (hp : ∀ j, IntAff (fun v => p v j)) (i : Fin M) :
    IntAff (fun v => Signal.Selection.numerator S (p v) i) := by
  have e : (fun v => Signal.Selection.numerator S (p v) i) =
      fun v => S.M.det * ∑ j ∈ Finset.univ, S.M.adjugate i j * p v j := rfl
  rw [e]
  exact (IntAff.sum Finset.univ _ fun j _ => (hp j).smul _).smul _

/-- The pivot inverse of the rational parts of the agreement is a rational
vector over the product of the two denominators. -/
theorem inverse_agree (S : DK.Frame M) (R : ∀ j, Phase.Parts J Ls (g j)) (α : Fin M → ℝ)
    (β : Fin M → Fin m' → ℝ) (x : Pt (J.n + m')) :
    Signal.Selection.inverse S
        (fun j => Phase.rational R (keptPart x) j + intPart (α j) (β j) (frozenPart x)) =
      DQ.frac (Signal.Selection.denominator S * Phase.commonQ R)
        (Signal.Selection.numerator S (agreeNum R α β x)) := by
  rw [← agreeNum_frac R α β x]
  exact Signal.Selection.fraction S _ _ (Phase.common_pos R)

end agree

end DX
end FourTerm
