module

public import FourTermBound.DVCZLawBound
public import FourTermBound.DVCZLawMean
public import FourTermBound.DVCZAlternative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

lemma sample_near (hk : 0 ≤ K) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hu : size (ball Γ r) ≤ 2*size (ball Γ w)) :
    (sample Γ K w).Near (ball Γ r)
      (exp (-K*(r-w))*size (univ : Finset G)/volume Γ K w) := by
  have hv := volume_pos Γ K w
  have hs := size_pos.mpr (ball_ne Γ hr)
  have hg := size_pos.mpr (univ_nonempty (α:=G))
  refine Law.near (ball_ne Γ hr) (by positivity) (fun x => (sample_atom hk w Γ x).trans ?_)
    (fun x hx => (sample_bad hk hr hx w).trans_eq ?_)
  · rw [div_le_div_iff₀ hv hs]
    linarith only [hu,volume_core Γ K hw]
  field_simp

lemma Usual.pair (h : Usual A C U b c t n)
    (hu : U.Nonempty) (hm : μ.Near U τ) :
    μ.pair.mean (Outside A C b c t) ≤ 4*(1/2)^n + 3*τ := by
  have he := size_pos.mpr hu
  apply (hm.pair (f:=Outside A C b c t) hu (fun x => flag_nn _)
    (fun x => by unfold Outside flag; split <;> norm_num)).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  apply le_of_mul_le_mul_left _ (mul_pos he he)
  rw [← pair_avg hu hu]
  exact h

def Concentrated (ν : Law G) (U : Finset G) (τ : ℝ) :=
  ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
    ν.mean f ≤ 4*ShiftRoth.avg U (fun x => ShiftRoth.avg U (fun y => f (x-y)))+3*τ

lemma Law.Near.control (h : μ.Near U τ) (hu : U.Nonempty) :
    Concentrated μ.pair U τ := fun _ hf hg => h.pair hu hf hg

def missed (U : Finset G) (z : G) : ℝ := flag (¬ ∃ x ∈ U, ∃ y ∈ U, x-y=z)

lemma Concentrated.outside (h : Concentrated μ U τ) :
    μ.mean (missed U) ≤ 3*τ := by
  apply (h (missed U) (fun x => flag_nn _) (fun x => by unfold missed flag; split <;> norm_num)).trans
  have he : ShiftRoth.avg U (fun x => ShiftRoth.avg U (fun y => missed U (x-y))) = 0 := by
    unfold ShiftRoth.avg
    have hx (x) (h : x ∈ U) : ∑ y ∈ U, missed U (x-y) = 0 :=
      sum_eq_zero fun y hy => flag_zero (by exact fun hn => hn ⟨x,h,y,hy,rfl⟩)
    rw [sum_eq_zero (fun x h => by rw [hx x h,zero_div]),zero_div]
  rw [he,mul_zero,zero_add]

end CZ
end FourTerm
