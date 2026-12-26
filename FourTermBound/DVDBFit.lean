module

public import FourTermBound.DVDBSubaverage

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

namespace Family
variable {P' : Family G ι} {z : ι → ℝ} {q : ι → G → ℝ}

def part (F : Family G ι) (h : G) (z : ι → ℝ) (i : ι) (x : G) :=
  z i*(F.left i x*F.right i (x+h))

/-- The function q keeps the part of each weight on which its
character values are controlled. Its complement may vary with x. -/
structure Fit (F : Family G ι) (h : G) (ρ : ℝ) (z : ι → ℝ) (q : ι → G → ℝ) : Prop where
  bounds : ∀ i, 0 ≤ z i ∧ z i ≤ F.weight i
  upper : ∀ x, ∑ i, F.part h z i x ≤ 1
  low : ∀ x, 1-ρ ≤ ∑ i, q i x
  valid : ∀ i x, 0 ≤ q i x ∧ q i x ≤ F.part h z i x

def Represents (F : Family G ι) (h : G) (ρ r : ℝ) (χ : CharG G) :=
  ∃ z q, F.Fit h ρ z q ∧
    ∀ i x y, 0 < q i x → 0 < q i y → ‖χ x-χ y‖ ≤ r

lemma approx_of_fit (hp : 1 ≤ p) (hw : Witness a p d Γ W)
    (hf : P'.Fit h (exp (-20*p)) z q)
    (hh : ∀ i x y, 0 < q i x → 0 < q i y → ∀ χ ∈ Γ, ‖χ x-χ y‖ ≤ precision a p) :
    P'.Approx p h W := by
  have he : ∀ i, ∃ y, ∀ x, 0 < q i x → 0 < q i y := by
    intro i
    by_cases hi : ∃ x, 0 < q i x
    · obtain ⟨y,hy⟩ := hi
      exact ⟨y,fun _ _ => hy⟩
    exact ⟨0,fun x hx => (hi ⟨x,hx⟩).elim⟩
  choose y hy using he
  let V := fun i => W (y i)
  have hc : Capped V 1 := ⟨fun _ => hw.cap.1 _,fun _ => hw.cap.2 _⟩
  refine ⟨fun i => z i*V i,fun i => ⟨mul_nonneg (hf.bounds i).1 (hc.1 i),
    (mul_le_of_le_one_right (hf.bounds i).1 (hc.2 i)).trans (hf.bounds i).2⟩,fun x => ?_⟩
  have hV := near_average (hw.cap.1 x) (hw.cap.2 x) (exp_pos (-20*p)).le (exp_pos _).le
    (hf.upper x) (hf.low x) (fun i => hf.valid i x) hc
    (fun i hi => hw.stable _ _ (hh i x (y i) hi (hy i x hi)))
  have ht : P'.combine h (fun i => z i*V i) x = ∑ i, P'.part h z i x*V i :=
    sum_congr rfl (fun _ _ => by unfold part; ring)
  rw [ht]
  apply hV.trans
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp (10*p) by
    linarith only [hp,add_one_le_exp (10*p)]) (exp_pos _).le)
  rw [← exp_add]; exact exp_monotone (by linarith only)

end Family
end DB
end FourTerm
