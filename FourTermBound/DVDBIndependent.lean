module

public import FourTermBound.DVDBTorus
public import FourTermBound.AEGreedy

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

lemma full_spec (hc : 1/2 < ‖spec (univ : Finset G) χ‖) (x : G) : χ x = 1 := by
  have hn : spec (univ : Finset G) χ ≠ 0 := norm_pos_iff.mp (by linarith only [hc])
  have he := coeff_shift (ShiftRoth.mass (univ : Finset G)) χ (-x)
  have hs : (fun i => ShiftRoth.mass (univ : Finset G) (i+-x)) =
      ShiftRoth.mass (univ : Finset G) := by
    ext
    simp [ShiftRoth.mass,ShiftRoth.flag]
  rw [hs,char_neg,starRingEnd_apply,starRingEnd_apply,star_star] at he
  exact mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)

lemma extends_independent (hd : dissoc univ Λ) (hr : 0 ≤ r)
    (hx : x ∈ ball Λ r) (h : size Λ*r < ‖χ x-1‖) :
    dissoc univ (insert χ Λ) := by
  intro S hs hn ψ hp
  by_cases he : χ ∈ S
  · obtain ⟨t,ht,rfl⟩ := hp
    by_contra! hh
    have hv := erase_bound hs he ht hr (show smallAt Λ r x from mem_ball.mp hx)
    rw [full_spec hh x,sub_self,norm_zero,zero_add] at hv
    exact h.not_ge hv
  exact hd S (fun y hy => (mem_insert.mp (hs hy)).resolve_left (fun e => he (e ▸ hy))) hn ψ hp

def Spans (Λ Ω : Finset (CharG G)) :=
  ∀ r : ℝ, 0 ≤ r → ∀ x ∈ ball Λ r, ∀ χ ∈ Ω, ‖χ x-1‖ ≤ (1+size Λ)*r

lemma independent_selection (Ω : Finset (CharG G)) :
    ∃ Λ ⊆ Ω, dissoc univ Λ ∧ Spans Λ Ω := by
  let W := Ω.powerset.filter (dissoc univ)
  have h : W.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro S hs hn
    exact False.elim (hn.ne_empty (subset_empty.mp hs))
  obtain ⟨Λ,hΛ,hmax⟩ := exists_max_image W Finset.card h
  obtain ⟨hl,hd⟩ := mem_filter.mp hΛ
  have hsub := mem_powerset.mp hl
  refine ⟨Λ,hsub,hd,?_⟩
  intro r hr x hx χ hχ
  rw [add_mul,one_mul]
  by_cases h : χ ∈ Λ
  · exact (mem_ball.mp hx _ h).trans (le_add_of_nonneg_right (mul_nonneg (size_nonneg _) hr))
  by_contra! he
  have hi := extends_independent hd hr hx (lt_of_le_of_lt (le_add_of_nonneg_left hr) he)
  have hn := hmax (insert χ Λ) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hχ hsub),hi⟩)
  rw [card_insert_of_notMem h] at hn
  omega

end DB
end FourTerm
