module

public import FourTermBound.DVCZIterations

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

variable {X Y : G → ℝ}

omit [AddCommGroup G] in
lemma choose_sign (hx : DC.Capped X 1) (F : G → ℝ) :
    ∃ A : Finset G, ∑ x, X x * F x ≤ ∑ x ∈ A, F x := by
  refine ⟨univ.filter (fun x => 0 ≤ F x),?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_of_le_one_left h (hx.2 _)
  exact mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (le_of_not_ge h)

lemma rectangle (hx : DC.Capped X 1) (hy : DC.Capped Y 1) (F : G → ℝ) :
    ∃ A C : Finset G, (∑ y, ∑ x, X x * Y y * F (x+y)) ≤ total A C F := by
  obtain ⟨A,ha⟩ := choose_sign hx (fun x => ∑ y, Y y * F (x+y))
  obtain ⟨C,hc⟩ := choose_sign hy (fun y => ∑ x ∈ A, F (x+y))
  refine ⟨A,C,?_⟩
  rw [sum_comm]
  simp only [mul_sum,← mul_assoc] at ha hc
  apply ha.trans
  rw [sum_comm,total,sum_comm (s:=A)]
  exact hc

omit [Fintype G] [AddCommGroup G] in
lemma weight_one (ha : A ⊆ B) (hc : C ⊆ B) (hb : B.Nonempty) :
    weight A C (size B) ≤ 1 := by
  rw [weight,pot]
  exact (mul_le_of_le_one_left (quart_nn _) (quart_low (density_one ha hb))).trans
    (quart_low (density_one hc hb))

lemma cut (h : Child univ f β (exp (-4*v))) : DC.CutAt β v f := by
  intro X Y hx hy
  obtain ⟨A,C,he⟩ := rectangle hx hy (fun z => f z-β)
  have hh := (h A (subset_univ A) C (subset_univ C) 0).trans
    (mul_le_of_le_one_right (exp_pos _).le
      (weight_one (subset_univ A) (subset_univ C) univ_nonempty))
  rw [node,show test f β 0 = fun z => f z-β by ext z; simp [test]] at hh
  apply le_trans _ hh
  simp only [av_eq,ShiftRoth.avg,← sum_div,div_div,sq]
  exact div_le_div_of_nonneg_right he (mul_nonneg (size_nonneg _) (size_nonneg _))

theorem Scheme.bound (S : Scheme) (hf : DC.Capped f (exp S.v))
    (hc : DC.Compared S.p b (4*exp (-S.p)) f) (hb : b ≤ 1+S.t/2) :
    DC.CutAt (1+100*S.t) S.v f := cut (S.indicators hf hc hb)

end CZ
end FourTerm
