module

public import FourTermBound.DVDBMasks
public import FourTermBound.DVDCMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
open DC
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

variable {ι : Type} [Fintype ι] {h : G}

structure Family (G ι : Type) where
  left : ι → G → ℝ
  right : ι → G → ℝ
  weight : ι → ℝ
  nn : ∀ i, 0 ≤ weight i

def diff (f : G → ℝ) (ε : ℝ) (h x : G) := (f x-ref ε)*f (x+h)

omit [AddCommGroup G] in
lemma av_sum (W : ι → G → ℝ) :
    av (fun x => ∑ i, W i x) = ∑ i, av (W i) :=
  (FourTerm.avg.commute_sum _ _ _).symm

namespace Family
variable (P : Family G ι)

def cost := ∑ i, P.weight i

def sumAt (f : G → ℝ) (ε : ℝ) (h : G) :=
  ∑ i, P.weight i * max 0 (shiftSum (fun x => (f x-ref ε)*P.left i x)
    (fun y => f y*P.right i y) h)

def combine (h : G) (z : ι → ℝ) (x : G) :=
  ∑ i, z i * (P.left i x*P.right i (x+h))

lemma nonneg (f : G → ℝ) (ε : ℝ) (h : G) : 0 ≤ P.sumAt f ε h :=
  sum_nonneg fun i _ => mul_nonneg (P.nn i) (le_max_left _ _)

lemma weighted (hz : ∀ i, versus f ε (P.left i) (P.right i) ≤ exp (-v)) :
    av (P.sumAt f ε) ≤ P.cost*exp (-v) := by
  rw [cost,sum_mul]
  unfold sumAt
  rw [av_sum]
  refine sum_le_sum fun i _ => ?_
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (hz i) (P.nn i)

lemma dominates (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ P.weight i) :
    av (fun x => diff f ε h x*P.combine h z x) ≤ P.sumAt f ε h := by
  simp only [combine,mul_sum]
  rw [av_sum]
  refine sum_le_sum fun i _ => ?_
  apply (av_congr (g:=fun x => z i * (((f x-ref ε)*P.left i x) *
    (f (x+h)*P.right i (x+h)))) (fun x => by unfold diff; ring)).le.trans
  rw [av_mul]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hz i).1).trans
    (mul_le_mul_of_nonneg_right (hz i).2 (le_max_left _ _))

end Family
end DB
end FourTerm
