module

public import FourTermBound.DVDBWitness
public import FourTermBound.DVDBTogether

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

variable {ι : Type} [Fintype ι] {W : G → ℝ} {η ρ : ℝ}

lemma subaverage {B C V : ι → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 ≤ η) (hr : 0 ≤ ρ)
    (hb : ∑ i, B i ≤ 1) (hc : 1-ρ ≤ ∑ i, C i)
    (hj : ∀ i, 0 ≤ C i ∧ C i ≤ B i) (hv : Capped V 1)
    (hd : ∀ i, 0 < C i → w-V i ≤ η) :
    w - ∑ i, B i*V i ≤ η+ρ := by
  have h₁ : w*(∑ i, C i) - ∑ i, B i*V i ≤ η*(∑ i, C i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have ht := mul_le_mul_of_nonneg_right (hj i).2 (hv.1 i)
    rcases (hj i).1.eq_or_lt with he'|he'
    · rw [← he'] at ht ⊢
      linarith only [ht]
    linarith only [ht,mul_le_mul_of_nonneg_right (hd i he') he'.le]
  have hu := (sum_le_sum (s:=univ) (fun i _ => (hj i).2)).trans hb
  linarith only [h₁,mul_le_mul_of_nonneg_left hu he,
    mul_le_mul_of_nonneg_left hc hw,mul_le_mul_of_nonneg_right hw' hr]

lemma near_average {B C V : ι → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 ≤ η) (hr : 0 ≤ ρ)
    (hb : ∑ i, B i ≤ 1) (hc : 1-ρ ≤ ∑ i, C i)
    (hj : ∀ i, 0 ≤ C i ∧ C i ≤ B i) (hv : Capped V 1)
    (hd : ∀ i, 0 < C i → |w-V i| ≤ η) :
    |w - ∑ i, B i*V i| ≤ η+ρ := by
  apply abs_sub_le_iff.mpr
  refine ⟨subaverage hw hw' he hr hb hc hj hv (fun i hi => (abs_sub_le_iff.mp (hd i hi)).1),?_⟩
  have ht := subaverage (sub_nonneg.mpr hw') (sub_le_self 1 hw) he hr hb hc hj
    (V:=fun i => 1-V i) ⟨fun i => sub_nonneg.mpr (hv.2 i),fun i => sub_le_self _ (hv.1 i)⟩
    (fun i hi => by linarith only [(abs_sub_le_iff.mp (hd i hi)).2])
  simp only [mul_sub,mul_one,sum_sub_distrib] at ht
  linarith only [ht,hb]

end DB
end FourTerm
