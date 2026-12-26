module

public import FourTermBound.DVXKeysPartner2

@[expose] public section

/-!
# The partner models of all keys, with the sizes chosen

Written by Claude (step C7 for `SampleContacts`, the numerical part, first
piece). `atlas_partners2` has thirteen free sizes and nine bills. Here they
are chosen from two numbers only, the slice scale `s` and the accuracy `g`
(the error function has mean at most four times `exp (-g)` for each key):

* the level is `exp lam` with `lam = n*s + s + budget^23 + g`, where `n` is
  the number of variables of the chart (`partnerLevel`);
* the net of slices has scale `100 * (lam + g + 1)` (`partnerNet`);
* the comparison scale `κ` is `4 * η + 3 * n + 1` with
  `η = (6 + 18 * n) * net + lam + g + 1` (`partnerEta`, `partnerScale`), so
  `κ` is about `7200 * n^2 * s`: the first power of the slice scale;
* the rate is `exp (-(κ^60))`, and the lists, the weights and the constant of
  the piece statement are at most `exp (2 * κ^60 + 3)`; the moduli are at most
  `exp (κ^60)`.

What is left as hypotheses: `κ^100 ≤ E p` (for the comparison) and
`n * s + κ^60 + g + 2 ≤ P p^7` (for the tolerance of the density bound).
In `atlas_partners` the same quantities are `exp (s^10000)`.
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

open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

section numbers

lemma two_pow_le_exp (k : ℕ) : (2:ℝ)^k ≤ exp k := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  calc (2:ℝ)^k ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = exp k := by rw [← exp_nat_mul,mul_one]

/-- The bill of the slice estimate when the rate is `exp (-(κ^60))`. -/
lemma sized_bill {n m : ℕ} (hm : m ≤ n) {κ η : ℝ} (hκ1 : 1 ≤ κ)
    (hκη : 4*η + 3*n + 1 ≤ κ) :
    (4:ℝ)^n * (exp (-κ) + exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60))))) ≤
      ((exp (-η))^2)^2 := by
  have h60 : κ ≤ κ^60 := le_self_pow₀ hκ1 (by decide)
  have hn2 : (2:ℝ)^n ≤ exp n := two_pow_le_exp n
  have hm2 : (2:ℝ)^m ≤ exp n :=
    (two_pow_le_exp m).trans (exp_monotone (Nat.cast_le.mpr hm))
  have h4 : (4:ℝ)^n = (2:ℝ)^n * (2:ℝ)^n := by
    rw [← mul_pow]
    norm_num
  have hc : exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60)))) ≤ exp n * exp (-κ) := by
    have e : exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60)))) =
        2^m * (exp (κ^60) * exp (-(κ^60)) * exp (-(κ^60))) := by ring
    rw [e,← exp_add (κ^60) (-(κ^60)),add_neg_cancel,exp_zero,one_mul]
    exact mul_le_mul hm2 (exp_monotone (neg_le_neg h60)) (exp_pos _).le (exp_pos _).le
  have h1n : (1:ℝ) ≤ exp n := one_le_exp (Nat.cast_nonneg n)
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have hpos : 0 < exp n * exp (-κ) := mul_pos (exp_pos _) (exp_pos _)
  have ha : exp (-κ) ≤ exp n * exp (-κ) := le_mul_of_one_le_left (exp_pos _).le h1n
  have hsum : exp (-κ) + exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60)))) ≤
      exp 1 * (exp n * exp (-κ)) := by
    calc exp (-κ) + exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60))))
        ≤ exp n * exp (-κ) + exp n * exp (-κ) := add_le_add ha hc
      _ = 2 * (exp n * exp (-κ)) := by ring
      _ ≤ exp 1 * (exp n * exp (-κ)) := mul_le_mul_of_nonneg_right h2 hpos.le
  have e2 : ((exp (-η))^2)^2 = exp (-(4*η)) := by
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e2,h4]
  calc (2:ℝ)^n * (2:ℝ)^n *
        (exp (-κ) + exp (κ^60) * (2^m * (exp (-(κ^60)) * exp (-(κ^60)))))
      ≤ exp n * exp n * (exp 1 * (exp n * exp (-κ))) :=
        mul_le_mul (mul_le_mul hn2 hn2 (by positivity) (exp_pos _).le) hsum
          (add_nonneg (exp_pos _).le (by positivity)) (by positivity)
    _ = exp (n + n + (1 + (n + -κ))) := by rw [exp_add,exp_add,exp_add,exp_add]
    _ ≤ exp (-(4*η)) := exp_monotone (by linarith only [hκη])

/-- The bill of the net of slices. -/
lemma sized_net {n : ℕ} {lam g s₁ η : ℝ} (hs₁ : s₁ = 100*(lam + g + 1))
    (hη : (6+18*n)*s₁ + lam + g + 1 ≤ η) :
    exp ((6+18*n)*s₁) * (exp lam * exp (-η)) + exp (-(s₁/100)) * exp lam ≤ exp (-g) := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h1 : exp ((6+18*n)*s₁) * (exp lam * exp (-η)) ≤ exp (-g - 1) := by
    rw [← exp_add,← exp_add]
    exact exp_monotone (by linarith only [hη])
  have h3 : exp (-(s₁/100)) * exp lam ≤ exp (-g - 1) := by
    rw [← exp_add,hs₁]
    exact exp_monotone (by linarith only)
  have e : exp (-g) = exp 1 * exp (-g - 1) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e]
  calc exp ((6+18*n)*s₁) * (exp lam * exp (-η)) + exp (-(s₁/100)) * exp lam
      ≤ exp (-g - 1) + exp (-g - 1) := add_le_add h1 h3
    _ = 2 * exp (-g - 1) := by ring
    _ ≤ exp 1 * exp (-g - 1) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le

/-- The bill of the discarded part. -/
lemma sized_tail {n : ℕ} {s g b23 lam κ60 tl P7 : ℝ} (hlam : n*s + s + b23 + g ≤ lam)
    (hs : 0 ≤ s) (hlk : lam ≤ κ60) (hk0 : 0 ≤ κ60) (htol : 4*tl ≤ exp (-P7))
    (htl0 : 0 ≤ tl) (hP : n*s + κ60 + g + 2 ≤ P7) :
    exp (n*s) * (exp b23 * (1/(2*exp lam)) + (1 + 1/exp (-κ60) + exp lam) * (2*tl)) ≤
      exp (-g) := by
  have hA : exp (n*s) * (exp b23 * (1/(2*exp lam))) ≤ exp (-g) / 2 := by
    rw [one_div,mul_inv,← exp_neg]
    have e : exp (n*s) * (exp b23 * (2⁻¹ * exp (-lam))) = exp (n*s + (b23 + -lam)) / 2 := by
      rw [exp_add,exp_add]
      ring
    rw [e]
    have h := exp_monotone (show n*s + (b23 + -lam) ≤ -g by linarith only [hlam,hs])
    linarith only [h]
  have hB : exp (n*s) * ((1 + 1/exp (-κ60) + exp lam) * (2*tl)) ≤ exp (-g) / 2 := by
    rw [one_div,← exp_neg,neg_neg]
    have h1 : (1:ℝ) ≤ exp κ60 := one_le_exp hk0
    have h2 : exp lam ≤ exp κ60 := exp_monotone hlk
    have h3 : (3:ℝ) ≤ exp 2 := by linarith only [add_one_le_exp (2:ℝ)]
    have hc : 1 + exp κ60 + exp lam ≤ exp 2 * exp κ60 := by
      calc 1 + exp κ60 + exp lam ≤ 3 * exp κ60 := by linarith only [h1,h2]
        _ ≤ exp 2 * exp κ60 := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    have ht : 2*tl ≤ exp (-P7) / 2 := by linarith only [htol]
    calc exp (n*s) * ((1 + exp κ60 + exp lam) * (2*tl))
        ≤ exp (n*s) * ((exp 2 * exp κ60) * (exp (-P7) / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          exact mul_le_mul hc ht (by linarith only [htl0])
            (mul_nonneg (exp_pos _).le (exp_pos _).le)
      _ = exp (n*s + (2 + κ60 + -P7)) / 2 := by
          rw [exp_add,exp_add,exp_add]
          ring
      _ ≤ exp (-g) / 2 := by
          have h := exp_monotone (show n*s + (2 + κ60 + -P7) ≤ -g by linarith only [hP])
          linarith only [h]
  rw [mul_add]
  linarith only [hA,hB]

/-- The size of the lists when the rate is `exp (-κ60)`. -/
lemma sized_list {κ60 : ℝ} (hk0 : 0 ≤ κ60) :
    2*(2*(1/(exp (-κ60))^2) + 1/exp (-κ60)) ≤ exp (2*κ60 + 3) := by
  have hX1 : 1 ≤ exp κ60 := one_le_exp hk0
  have e1 : 1/exp (-κ60) = exp κ60 := by rw [one_div,← exp_neg,neg_neg]
  have e2 : 1/(exp (-κ60))^2 = exp κ60 * exp κ60 := by
    rw [one_div,← inv_pow,← exp_neg,neg_neg,sq]
  have e3 : exp (2*κ60 + 3) = exp κ60 * exp κ60 * (exp 1 * exp 1 * exp 1) := by
    rw [← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h4 : (4:ℝ) ≤ exp 1 * exp 1 := by nlinarith only [h2]
  have h8 : (8:ℝ) ≤ exp 1 * exp 1 * exp 1 := by nlinarith only [h4,h2]
  have hXX : exp κ60 ≤ exp κ60 * exp κ60 := le_mul_of_one_le_left (exp_pos _).le hX1
  have hpos : 0 ≤ exp κ60 * exp κ60 := mul_nonneg (exp_pos _).le (exp_pos _).le
  have hp := mul_nonneg hpos (sub_nonneg.mpr h8)
  rw [e1,e2,e3]
  linarith only [hp,hXX,hpos]

end numbers

/-- The logarithm of the level of the partner models. -/
def partnerLevel (n : ℕ) (s g b₀ : ℝ) : ℝ := n*s + s + b₀^23 + g

/-- The scale of the net of slices of the partner models. -/
def partnerNet (n : ℕ) (s g b₀ : ℝ) : ℝ := 100*(partnerLevel n s g b₀ + g + 1)

/-- The accuracy on one slice of the net. -/
def partnerEta (n : ℕ) (s g b₀ : ℝ) : ℝ :=
  (6+18*n)*partnerNet n s g b₀ + partnerLevel n s g b₀ + g + 1

/-- The comparison scale of the partner models: about `7200 * n^2 * s`. -/
def partnerScale (n : ℕ) (s g b₀ : ℝ) : ℝ := 4*partnerEta n s g b₀ + 3*n + 1

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

lemma site_le_total (A : Chart p w U) : I.n ≤ A.total := by
  show I.n ≤ I.n + 32 + DS.rest p A.a + A.actual
  omega

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The partner models of all keys for the cut-off function and every fixed
orbit, under the sampling rule of an atlas, at the slice scale `s` and with
accuracy `g`, with every other size chosen. -/
theorem atlas_partners_sized {s g : ℝ} (hs : 100 ≤ s) (hg : 0 ≤ g)
    (hEκ : (partnerScale ((S.actualDensities call).atlas y).total s g (budget p w))^100 ≤ E p)
    (hP : ((S.actualDensities call).atlas y).total*s +
      (partnerScale ((S.actualDensities call).atlas y).total s g (budget p w))^60 + g + 2 ≤
        P p^7)
    {Nm Mq : ℕ}
    (hNm : exp (2*(partnerScale ((S.actualDensities call).atlas y).total s g
      (budget p w))^60 + 3) ≤ Nm)
    (hMq : exp ((partnerScale ((S.actualDensities call).atlas y).total s g
      (budget p w))^60) ≤ Mq)
    {d' k' : ℕ} (F : Test d' k') (Hh : ℝ) (a : Pt I.n → ℝ) :
    ∀ gs : Orbit I.n d' k',
      ∃ (NN : DN.Menu.Key d' k' → ℕ) (ξ : ∀ j, Fin (NN j) → Fin I.n → ℝ)
        (qq : ∀ j, Fin (NN j) → ℕ) (u : Drawn ((S.actualDensities call).atlas y) → ℝ),
        (∀ j, NN j ≤ Nm) ∧ (∀ j i, 0 < qq j i ∧ qq j i ≤ Mq) ∧
        (∀ R ∈ (S.draw call y).nodes, 0 ≤ u R) ∧
        (S.draw call y).apply u ≤ ((DN.Menu.keys d' k' Hh).card:ℝ) * (4*exp (-g)) ∧
        ∀ R ∈ (S.draw call y).nodes, ∀ j ∈ DN.Menu.keys d' k' Hh,
          PieceModel ((S.actualDensities call).atlas y).box R.R.site
            (keyFun F Hh gs (clampOne a) j) s
            (exp (2*(partnerScale ((S.actualDensities call).atlas y).total s g
              (budget p w))^60 + 3)) (u R) (ξ j) (qq j) := by
  intro gs
  have hb1 : 1 ≤ budget p w := by linarith only [S.reference.big,budget_ge p w]
  have hb23 : budget p w ≤ (budget p w)^23 := le_self_pow₀ hb1 (by decide)
  have hn0 : (0:ℝ) ≤ (((S.actualDensities call).atlas y).total:ℝ) := Nat.cast_nonneg _
  have hns0 : 0 ≤ (((S.actualDensities call).atlas y).total:ℝ) * s :=
    mul_nonneg hn0 (by linarith only [hs])
  have hns : (((S.actualDensities call).atlas y).total:ℝ) ≤
      (((S.actualDensities call).atlas y).total:ℝ) * s :=
    le_mul_of_one_le_right hn0 (by linarith only [hs])
  have hlam : partnerLevel ((S.actualDensities call).atlas y).total s g (budget p w) =
      (((S.actualDensities call).atlas y).total:ℝ)*s + s + (budget p w)^23 + g := rfl
  have hnet : partnerNet ((S.actualDensities call).atlas y).total s g (budget p w) =
      100*(partnerLevel ((S.actualDensities call).atlas y).total s g (budget p w) + g + 1) :=
    rfl
  have heta : partnerEta ((S.actualDensities call).atlas y).total s g (budget p w) =
      (6+18*(((S.actualDensities call).atlas y).total:ℝ)) *
        partnerNet ((S.actualDensities call).atlas y).total s g (budget p w) +
      partnerLevel ((S.actualDensities call).atlas y).total s g (budget p w) + g + 1 := rfl
  have hkap : partnerScale ((S.actualDensities call).atlas y).total s g (budget p w) =
      4*partnerEta ((S.actualDensities call).atlas y).total s g (budget p w) +
        3*(((S.actualDensities call).atlas y).total:ℝ) + 1 := rfl
  generalize partnerScale ((S.actualDensities call).atlas y).total s g (budget p w) = κ
    at hEκ hP hNm hMq hkap ⊢
  generalize partnerEta ((S.actualDensities call).atlas y).total s g (budget p w) = η
    at heta hkap
  generalize partnerNet ((S.actualDensities call).atlas y).total s g (budget p w) = s₁
    at hnet heta
  generalize partnerLevel ((S.actualDensities call).atlas y).total s g (budget p w) = lam
    at hlam hnet heta
  have hlam0 : 0 ≤ lam := by linarith only [hlam,hns0,hs,hb23,hb1,hg]
  have hs₁0 : 0 ≤ s₁ := by linarith only [hnet,hlam0,hg]
  have hprod : s₁ ≤ (6+18*(((S.actualDensities call).atlas y).total:ℝ)) * s₁ :=
    le_mul_of_one_le_left hs₁0 (by linarith only [hn0])
  have hη0 : s₁ + lam ≤ η := by linarith only [heta,hprod,hg]
  have hκη : η ≤ κ := by linarith only [hkap,hη0,hs₁0,hlam0,hn0]
  have hκ1 : 1 ≤ κ := by linarith only [hkap,hη0,hs₁0,hlam0,hn0]
  have h60 : κ ≤ κ^60 := le_self_pow₀ hκ1 (by decide)
  have hk0 : 0 ≤ κ^60 := by linarith only [h60,hκ1]
  obtain ⟨NN,ξ,qq,u,hN,hq,hu0,hu,hmod⟩ := atlas_partners2 S call y
    (b₀ := budget p w) (κ := κ) (s := s) (s₁ := s₁) (L := exp lam) (ρ := exp (-(κ^60)))
    (ε := exp (-η)) (e₁ := exp (-g)) (e₂ := exp (-g)) (l := exp (2*κ^60 + 3))
    (Cw := exp (2*κ^60 + 3)) le_rfl
    ((pow_le_pow_right₀ hb1 (by decide : 100 ≤ 200000)).trans call.late.dr)
    (by linarith only [hb23,hlam,hns0,hs,hg,hη0,hs₁0,hκη]) hEκ
    (by linarith only [hnet,hlam0,hg])
    (by linarith only [hnet,hlam,hns0,hb23,hb1,hg])
    (by linarith only [hnet,hlam,hns,hns0,hs,hb23,hb1,hg,hlam0])
    (by linarith only [hη0,hκη,hlam0])
    (one_le_exp hlam0) (exp_pos _) (exp_pos _)
    (sized_bill (site_le_total ((S.actualDensities call).atlas y)) hκ1
      (by linarith only [hkap]))
    (sized_net hnet (by linarith only [heta]))
    (sized_tail (by linarith only [hlam]) (by linarith only [hs])
      (by linarith only [hη0,hκη,hs₁0,h60]) hk0 (tol_cost call)
      (show 0 ≤ tol p from (exp_pos _).le) hP)
    (sized_list hk0) hs le_rfl (exp_monotone (by linarith only [hk0])) hNm hMq F Hh a gs
  exact ⟨NN,ξ,qq,u,hN,hq,hu0,hu.trans_eq (by ring),hmod⟩

end atlas

end DX
end FourTerm
