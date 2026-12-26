module

public import FourTermBound.DVDCShiftRegular

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {s : Finset (Fin q)} {i : Fin q} {Y : Fin q → G} {W : G → ℝ} {ρ : ℝ}

variable {σ : ℝ}

variable {H L : ℝ}

variable (hh : 2 ≤ H) (hl : 2 ≤ L)

variable {μ φ : G → ℝ} {χ : G → ℂ}

lemma both (hm : av μ = 1) (χ : G → ℂ) (i s : Bool) :
    av (masked μ (mask χ i s)) + av (masked μ (mask χ i (!s))) = 2 := by
  have he (x) : masked μ (mask χ i s) x + masked μ (mask χ i (!s)) x = 1 + μ x := by
    rw [masked,masked,mask_flip]
    ring
  simp only [← av_add,he]
  rw [av_add,av_const,hm]
  norm_num

include hh hl in
theorem all_tests (hc : Capped μ (exp L)) (hm : av μ = 1)
    (hf : ∀ f, Family μ f → Stable H L f) :
    Tests (order H L) (allowance H) μ := by
  have hn : Family μ μ := Or.inl rfl
  have hu := allowance_large hh
  refine ⟨(hf μ hn).control hh hl hc (by linarith only [hm,hu]),?_⟩
  intro χ hχ i s
  have hp (s) : Family μ (masked μ (mask χ i s)) := Or.inr ⟨χ,hχ,i,s,rfl⟩
  have he := (hf _ (hp (!s))).mean hh hl ((hp (!s)).cap hl hc)
  exact (hf _ (hp s)).control hh hl ((hp s).cap hl hc)
    (by linarith only [he,both hm χ i s])

lemma excess_monotone {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : excess a ≤ excess b :=
  mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_left₀ ha hb 6) le_rfl) (by norm_num)

lemma priced (hH : 10^150 ≤ H) :
    416*excess (allowance H) < 1/32^64 := by
  have hu : 2 ≤ H := le_trans (by norm_num) hH
  have he : allowance H ≤ 1+2*(10^150:ℝ)⁻¹ :=
    add_le_add_right (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hH) (by norm_num)) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (excess_monotone (zero_le_one.trans (allowance_large hu)) he) (by norm_num : (0:ℝ) ≤ 416))
  norm_num [excess]

end DC
end FourTerm
