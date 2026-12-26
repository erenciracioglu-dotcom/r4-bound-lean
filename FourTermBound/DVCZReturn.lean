module

public import FourTermBound.DVCZReindex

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

def Stable (μ : Law G) (V : Finset G) (q : ℝ) :=
  ∀ u ∈ V, ∀ v ∈ V, ∀ z,
    μ.prob z ≤ q*μ.prob (z-(u+v)) ∧ μ.prob (z-(u+v)) ≤ q*μ.prob z

lemma stable_pair (hk : 0 ≤ K) (hr : 0 ≤ r) (hv : V ⊆ ball Γ r)
    (hc : K*(r+r) ≤ η) (w : ℝ) : Stable (sample Γ K w).pair V (exp η) := by
  intro x hx y hy z
  have hh : x+y ∈ ball Γ (r+r) := ball_add (hv hx) (hv hy) le_rfl
  have hm := ball_sym Γ _ _ hh
  have he {u : G} (h : u ∈ ball Γ (r+r)) (z : G) :=
    (sample Γ K w).pair_shift (z:=u)
      (fun s => sample_change hk (add_nonneg hr hr) h hc s w) z
  exact ⟨by simpa using he hh (z-(x+y)),by simpa only [sub_eq_add_neg] using he hm z⟩

lemma Stable.upper (h : Stable μ V q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β') (hp : q^2 * β' ≤ β) (hf : ∀ x, 0 ≤ f x)
    (hx : x ∈ V) (hy : y ∈ V) (z : G) :
    μ.prob z * (f z-β) ≤ q * (μ.prob (z-(x+y)) * (f z-β')) := by
  obtain ⟨h₁,h₂⟩ := h x hx y hy z
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hβ) hq
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (hf z),
    mul_le_mul_of_nonneg_left hp (μ.nn z)]

lemma return_bound (ha : Covers P A V) (hp : P.Nonempty) (hv : V.Nonempty)
    (h : Stable μ V q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β') (hβ' : q^2 * β' ≤ β) (hf : ∀ x, 0 ≤ f x)
    (hb : 0 < b) (C : Finset G) :
    joint μ A C b (fun x => f x-β) ≤
    q*(size P/b) * returned μ P V A C (fun x => f x-β') := by
  have hm (x) (hx : x ∈ V) (y) (hy : y ∈ V) :
      total A C (fun z => μ.prob z*(f z-β)) ≤
      q*total A C (fun z => μ.prob (z-(x+y))*(f z-β')) := by
    simp only [total,mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h.upper hq hβ hβ' hf hx hy _
  have hg := sum_le_sum fun x hx => sum_le_sum (hm x hx)
  simp only [sum_size_mul,← mul_sum] at hg
  rw [joint_eq,returned_eq ha]
  have hs := size_pos.mpr hp
  have hs' := size_pos.mpr hv
  field_simp
  linarith only [hg]

end CZ
end FourTerm
