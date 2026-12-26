module

public import FourTermBound.DVDBFit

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

def power (F : Family G ι) (n : ℕ) : Family G (Fin n → ι) where
  left i x := ∏ j, F.left (i j) x
  right i x := ∏ j, F.right (i j) x
  weight i := ∏ j, F.weight (i j)
  nn i := prod_nonneg (fun j _ => F.nn (i j))

omit [Fintype G] [AddCommGroup G] in
lemma cost_power (F : Family G ι) (n : ℕ) :
    (F.power n).cost = F.cost^n := by
  unfold cost power
  simp only
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => ι) (fun _ : Fin n => F.weight)]
  simp only [prod_const,card_univ,Fintype.card_fin]

omit [Fintype G] [AddCommGroup G] [Fintype ι] in
lemma right_power (hc : ∀ i, Capped (P'.right i) 1) (i : Fin n → ι) :
    Capped ((P'.power n).right i) 1 := by
  simp only [power]
  exact ⟨fun x => prod_nonneg fun j _ => (hc (i j)).1 x,
    fun x => prod_le_one₀ (fun j _ => (hc (i j)).1 x) (fun j _ => (hc (i j)).2 x)⟩

lemma bernoulli (_hr : 0 ≤ ρ) (hu : ρ ≤ 1) (n : ℕ) : 1 - (n:ℝ)*ρ ≤ (1-ρ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu))
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg ρ)]

omit [Fintype ι] [Fintype G] in
lemma part_power (F : Family G ι) (n : ℕ) (z : Fin n → ι → ℝ)
    (i : Fin n → ι) (x h : G) :
    (F.power n).part h (fun t => ∏ j, z j (t j)) i x = ∏ j, F.part h (z j) (i j) x := by
  simp only [part,power,prod_mul_distrib]

omit [Fintype G] in
lemma Fit.power_fit {z : Fin n → ι → ℝ} {q : Fin n → ι → G → ℝ}
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hn : (n:ℝ)*ρ ≤ η)
    (hf : ∀ j, P'.Fit h ρ (z j) (q j)) :
    (P'.power n).Fit h η (fun i => ∏ j, z j (i j)) (fun i x => ∏ j, q j (i j) x) := by
  constructor
  · intro i
    simp only [Family.power]
    exact ⟨prod_nonneg (fun j _ => ((hf j).bounds _).1),
      prod_le_prod₀ (fun j _ => ((hf j).bounds _).1) (fun j _ => ((hf j).bounds _).2)⟩
  · intro x
    simp only [part_power]
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => ι) (fun j i => P'.part h (z j) i x)]
    exact prod_le_one₀ (fun j _ => sum_nonneg (fun i _ =>
      ((hf j).valid i x).1.trans ((hf j).valid i x).2)) (fun j _ => (hf j).upper x)
  · intro x
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => ι) (fun j i => q j i x)]
    apply le_trans ((sub_le_sub_left hn 1).trans (bernoulli hr hu n))
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=(univ : Finset (Fin n))) (fun _ _ => sub_nonneg.mpr hu)
        (fun j _ => (hf j).low x)
  intro i x
  rw [part_power]
  exact ⟨prod_nonneg fun j _ => ((hf j).valid _ _).1,
    prod_le_prod₀ (fun j _ => ((hf j).valid _ _).1) (fun j _ => ((hf j).valid _ _).2)⟩

end Family
end DB
end FourTerm
