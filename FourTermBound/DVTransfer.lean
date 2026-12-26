module

public import FourTermBound.DVMaskCost
public import FourTermBound.DVGated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
attribute [local irreducible] B T P
namespace DT
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}

/-- Data at fixed auxiliary labels after the two replacements in DT.
The product is evaluated with both adjustments still in the factors. -/
structure Term (O : Outputs S) where
  q : ℕ
  pos : 0 < q
  small : (q:ℝ) ≤ exp (B p^200)
  gate : Gate I.n d S.s S.n
  K : Factors S O.a
  z : Vec O.a
  R : Ramp I.n (B p)
  det : ℝ
  det_cap : 0 ≤ det ∧ det ≤ exp (B p^13)

namespace Term
variable {O : Outputs S} (T : Term O)

def allowed (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  let q := S.V.step*T.q
  T.gate (rems q i) (rems q (S.beta i)) (rems q u) (rems q v)

def integrand (f : Pt I.n → ℝ) (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  if T.allowed i u v ∧ S.active i ∧ O.omitted i then
    T.R.val (normalized I i) * cutoff (S.localArg i) *
      shape (radius (B p)) (O.real i - T.z) *
      (f i * S.weight i u v (T.K.score O.E O.H T.z i u v))
  else 0

def score (f : Pt I.n → ℝ) := mean I.sites S.J S.V (T.integrand f)

def price :=
  (S.V.step:ℝ)^I.n * (T.q:ℝ)^O.a * T.det *
    (radius (B p))⁻¹^O.a * massFactor O.N

lemma integrand_eq (f : Pt I.n → ℝ) {i : Pt I.n} (hi : i ∈ I.sites)
    (u : Pt S.s) (v : Pt S.n) :
    T.integrand f i u v =
      gated (S.V.step*T.q) S.beta T.gate
        (S.field f (O.mask T.R T.z) (T.K.coeff O.E O.H) (T.K.combined O.E T.z)) i u v := by
  rw [integrand,gated]
  change _ = if T.allowed i u v then
    S.field f (O.mask T.R T.z) (T.K.coeff O.E O.H) (T.K.combined O.E T.z) i u v else 0
  by_cases ht : T.allowed i u v
  · rw [ite_eq_left ht,Setup.field]
    by_cases ha : S.active i
    · rw [ite_eq_left ha,Outputs.mask,O.omitted_eq hi ha]
      by_cases ho : O.omitted i <;>
        simp only [ht,ha,ho,and_self,ite_true,ite_false,and_false,mul_one,mul_zero,zero_mul,
          Factors.score_eq,Outputs.real,Outputs.tentWeight]
    · simp only [ht,ha,false_and,and_false,ite_false]
  · simp only [ht,false_and,ite_false]

theorem restore (f : Pt I.n → ℝ) (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    (hs : S.μ * exp (-(B p^210)) ≤ T.score f) : GatedScore S f := by
  refine ⟨O.mask T.R T.z,T.K.coeff O.E O.H,T.K.combined O.E T.z,T.q,T.gate,
    O.mask_bounds _ _ hx hd,T.pos,T.small,hs.trans_eq ?_⟩
  exact avg.congr fun i hi => avg.congr fun u _ => avg.congr fun v _ => T.integrand_eq f hi u v

end Term
end DT
end FourTerm
