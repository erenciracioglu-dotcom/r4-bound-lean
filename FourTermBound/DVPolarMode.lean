module

public import FourTermBound.DVPolar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

open DK Grid
variable {o : κ} {R : κ → κ → Pt d}

def contract (R : κ → κ → Pt d) (a c : κ → ℤ) : Pt d := fun k =>
  ∑ s, ∑ t, (a s*c t + a t*c s)*R s t k

def pair (R : κ → κ → Pt d) (Y : κ → κ → Vec d) :=
  ∑ s, ∑ t, rowValue (R s t) (Y s t)

def character (R : κ → κ → Pt d) (D : ℕ) (Y : κ → κ → Vec d) :=
  wave (pair R Y / D)

omit [Fintype κ] in
lemma polar_delta (o : κ) (U : Fiber I d) (X : Panel I.n κ)
    (i j : Fin I.n) (a c : κ → ℤ) (y z : ℕ) (s t : κ) (k : Fin d) :
    polar o U (X+stepRow i a y+stepRow j c z) s t k - polar o U (X+stepRow i a y) s t k -
      (polar o U (X+stepRow j c z) s t k - polar o U X s t k) =
      z * (((a s:ℝ)*c t + a t*c s) * hessian (U.C k) i j) * y := by
  unfold polar
  rw [add_sub_add_comm,add_sub_add_comm (raw _ _ (X+stepRow j c z) _ _),
    add_sub_add_comm,raw_delta,raw_delta]
  simp only [row_bilinear,hessian]
  ring

omit [DecidableEq κ] in
lemma pair_flat (R : κ → κ → Pt d) (Y : κ → κ → Vec d) :
    pair R Y = ∑ k, ∑ s, ∑ t, (R s t k:ℝ) * Y s t k := by
  unfold pair rowValue
  rw [sum_comm (f:=fun k s => ∑ t, (R s t k:ℝ) * Y s t k)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]

theorem pair_delta (o : κ) (U : Fiber I d) (R : κ → κ → Pt d)
    (D : ℕ) (a c : κ → ℤ) :
    Delta U D (contract R a c) a c (fun X => pair R (polar o U X) / D) := by
  intro i j X y z
  simp only [← sub_div,pair_flat,← sum_sub_distrib,← mul_sub,polar_delta,mixed,
    rowValue,contract,Int.cast_sum,Int.cast_mul,Int.cast_add]
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  congr 1
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring

theorem mode (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (hs : Rows I S b)
    (hD : 0 < D) (hd : (D:ℝ) ≤ exp b) (hk : b^4 ≤ k) (hi : I.Long k)
    (h : Ranked U (exp k)) (hr : smallRow (contract R a c) (exp k))
    (hz : ∃ z, U.W.mem z ∧ rowValue (contract R a c) z ≠ 0)
    (ha : ∀ t, |(a t:ℝ)| ≤ exp b) (hc : ∀ t, |(c t:ℝ)| ≤ exp b)
    (hf : ∀ X, ‖F X‖ ≤ 1) (hw : SplitWeight a c F) (o : κ) :
    ‖cavg (avg.rectangle S) (fun X => F X * character R D (polar o U X))‖ ≤ exp (-b) :=
  two_shifts hb hn hs hD hd hk hi h hr hz ha hc hf hw (pair_delta o U R D a c)

end DM
end FourTerm
