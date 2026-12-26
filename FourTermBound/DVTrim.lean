module

public import FourTermBound.DVPreMod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B P T
namespace DT
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S}

structure Trim (M : Modular O) where
  α : Type
  Q : Rule α
  R : α → DQ.Branch M.D
  small : ∀ z, ((R z).g:ℝ) ≤ exp (B p^200)
  err : ∀ i b u v F, DQ.TestMod M.D.M F →
      |M.D.conditional i b u v F - Q.apply (fun z => (R z).reweight i b u v F)| ≤ DQ.tail (B p)

namespace Trim
variable {M : Modular O} (H : Trim M) (Y : Label O) (f : Pt I.n → ℝ)

def term (z : H.α) := Y.term M (H.R z) (H.small z)

def test (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  H.Q.apply (fun z => (H.R z).reweight i (O.deck i) u v (Y.evalAt M i u v))

def reduced (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  S.costAt (Y.factor f) i u v * H.test Y i u v

lemma mean_eq :
    mean I.sites S.J S.V (H.reduced Y f) =
      H.Q.apply (fun z => (H.term Y z).price * (H.term Y z).score f) := by
  simp only [Term.score,← mean.mul]
  rw [mean.rule I.sites S.J S.V H.Q (fun z i u v =>
    (H.term Y z).price * (H.term Y z).integrand f i u v)]
  apply mean.congr
  intro i _ u _ v _
  rw [reduced,test,← Rule.mul]
  exact H.Q.congr fun z _ => Y.lift_eq M f _ (H.small z) i u v

lemma pointwise (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p)
    {i : Pt I.n} (hf : |f i| ≤ 1) (u : Pt S.s) (v : Pt S.n) :
    |Y.full M f i u v - H.reduced Y f i u v| ≤
      (exp (B p^82) * DQ.tail (B p)) *
      S.costAt (fun t => indicator (S.active t)) i u v := by
  have he : |Y.density M i u v - H.test Y i u v| ≤ DQ.tail (B p) :=
    H.err _ _ _ _ _ (Y.test M i u v)
  rw [Label.full,reduced,← mul_sub,abs_mul,Setup.costAt,Setup.costAt,abs_mul,
    abs_of_nonneg (S.weight_nonneg i u v)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (Y.factor_bound hx hd hf) (S.weight_nonneg i u v)) he (abs_nonneg _)
      (mul_nonneg (mul_nonneg (exp_pos _).le ?_) (S.weight_nonneg i u v))).trans
  · exact le_of_eq (by ring)
  · unfold indicator
    split <;> norm_num

theorem average_error (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1) :
    |Y.value M f - H.Q.apply (fun z => (H.term Y z).price * (H.term Y z).score f)| ≤
      threshold (B p) S.μ / 100 := by
  rw [← mean_eq,Label.value]
  apply (mean.close I.sites S.J S.V
    (fun i hi u _ v _ => H.pointwise Y f hx hd (hf i hi) u v)).trans
  rw [mean.mul]
  apply le_trans _ (mod_error_budget hx S.μ_pos)
  rw [mul_assoc (exp _ * DQ.tail _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold DQ.tail; positivity)
  apply (S.paid hx hd ?_).trans
  · exact mul_le_mul_of_nonneg_left S.upper (exp_pos _).le
  · intro i _
    unfold indicator
    split <;> norm_num

end Trim
end DT
end FourTerm
