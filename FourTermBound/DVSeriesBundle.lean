module

public import FourTermBound.DVExpProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

abbrev Words (ι : Type) (j : ℕ) := ι → Pos j → ℤ

structure Bundle (ι : Type) (j : ℕ) where
  scale : ι → ℝ
  side : ι → ℕ
  F : ι → (Pos j → ℤ) → ℂ
  c : ι → (Pos j → ℤ) → ℂ

namespace Bundle
open Spectrum
variable (P : Bundle ι j)

def Sound (a R : ℝ) :=
  ∀ i, Estimate j (P.side i) (P.scale i) a R (P.F i) (P.c i)
def Range (a : ℝ) (z : Words ι j) :=
  ∀ i k, |(z i k:ℝ)| ≤ exp (a^3)*P.scale i
def indices (R : ℝ) : Finset (Words ι j) :=
  Fintype.piFinset fun i => kept (P.side i) (P.c i) R
def weight (x : Words ι j) := ∏ i, coefficient (P.side i) (P.scale i) (P.c i) (x i)
def phaseAt (x z : Words ι j) := ∏ i, osc (P.side i) (x i) (z i)
def original (z : Words ι j) := ∏ i, P.F i (z i)
def partialSum (R : ℝ) (i : ι) (z : Pos j → ℤ) :=
  ∑ x ∈ kept (P.side i) (P.c i) R,
    coefficient (P.side i) (P.scale i) (P.c i) x * osc (P.side i) x z
def series (R : ℝ) (z : Words ι j) :=
  ∑ x ∈ P.indices R, P.weight x * P.phaseAt x z

lemma distribute (z : Words ι j) :
    P.series R z = ∏ i, P.partialSum R i (z i) := by
  simp only [series,indices,weight,phaseAt,← prod_mul_distrib,partialSum,prod_univ_sum]

variable {P : Bundle ι j} {z : Words ι j} (h : P.Sound a R)
include h

lemma count : ((P.indices R).card:ℝ) ≤ exp (Fintype.card ι * (200*R)) := by
  rw [indices,Fintype.card_piFinset,Nat.cast_prod,exp_nat_mul,← card_univ]
  exact (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (h i).size)).trans_eq
    (prod_const _)

lemma weight_sum : ∑ x ∈ P.indices R, ‖P.weight x‖ ≤ exp (Fintype.card ι*(10001*a^3)) := by
  have ht := prod_le_prod₀ (s:=univ)
    (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => (h i).weight)
  rw [prod_univ_sum,prod_const,card_univ,← exp_nat_mul] at ht
  simpa only [weight,norm_prod,indices] using ht

lemma cap (hz : P.Range a z) : ‖P.original z‖ ≤ exp (Fintype.card ι*(10001*a^3)) := by
  rw [← card_univ]
  exact cost fun i _ => (h i).cap _ (hz i)

omit [Fintype ι] in
lemma partial_cap (i : ι) (v : Pos j → ℤ) : ‖P.partialSum R i v‖ ≤ exp (10001*a^3) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,osc,wave.norm,mul_one]
  exact (h i).weight

lemma bound (ha : 0 ≤ a) (hz : P.Range a z) :
    ‖P.original z-P.series R z‖ ≤
      Fintype.card ι * exp (Fintype.card ι*(10001*a^3)-R) := by
  rw [distribute,← card_univ]
  exact prod_change (by positivity) (fun i _ => (h i).cap _ (hz i))
    (fun i _ => partial_cap h i _) (fun i _ => (h i).error _ (hz i))

end Bundle
end Series
end Cubes
end FourTerm
