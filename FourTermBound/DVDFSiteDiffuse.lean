module

public import FourTermBound.DVDFSiteMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

variable [Fintype β] {f : (β → α) → ℝ}

variable {d : Ω → ℝ} {v c l : ℝ}

lemma scales (hb : 100 ≤ B) (hv : 0 ≤ v) (hl : exp (-B) ≤ l) :
    exp (-(100*B)) ≤ 4*l*(v+exp (-(20*B))) ∧
    exp (-(100*B)) ≤ 4*(v+exp (-(20*B))) := by
  have hh := (exp_pos _).trans_le hl
  constructor
  · apply le_trans _ (mul_le_mul (hl.trans (show l ≤ 4*l by linarith only [hh]))
      (le_add_of_nonneg_left hv) (exp_pos _).le (by positivity))
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  apply le_trans _ (show exp (-(20*B)) ≤ 4*(v+exp (-(20*B))) by
    linarith only [hv,exp_pos (-(20*B))])
  exact exp_monotone (by linarith only [hb])

lemma Bench.diffuse (h : Bench μ ν X a d s B c l v) (hp : Precision μ ν X B (j+1))
    (hl : exp (-B) ≤ l) (ht : t ⊆ s) (hk : t.card ≤ ⌈100*B⌉₊)
    (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    Diffuse (pin μ t w) (restricted ν μ X t w) X
      (fun x => a x/(8*l*(v+exp (-(20*B))))) (s \ t) B ∧
    Diffuse (pin μ t w) (restricted ν μ X t w) X
      (fun x => d x/(8*(v+exp (-(20*B))))) (s \ t) B := by
  obtain ⟨hA,hD⟩ := scales hp.large h.value.1 hl
  have h1 := h.top.diffuse hp hA h.first ht hk hw
  have h2 := h.base.diffuse hp hD h.second ht hk hw
  rw [← mul_assoc,← mul_assoc,show (2:ℝ)*4=8 by norm_num] at h1
  rw [← mul_assoc,show (2:ℝ)*4=8 by norm_num] at h2
  exact ⟨h1,h2⟩


end Peel
end DF.Tensor
end FourTerm
