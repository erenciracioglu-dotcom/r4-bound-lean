module

public import FourTermBound.DVDBDiscard
public import FourTermBound.DVDBFineChoice
public import FourTermBound.DVDBContinuity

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

variable {H ρ : ℝ}

structure Witness (a p : ℝ) (d : G → ℝ) (Λ : Finset (CharG G)) (W : G → ℝ) : Prop where
  count : size Λ ≤ 20000*a*p
  strong : ∀ χ ∈ Λ, significant a p d χ
  cap : Capped W 1
  gain : exp (-5*p) ≤ av (fun x => d x*W x)
  stable : ∀ x y, (∀ χ ∈ Λ, ‖χ x-χ y‖ ≤ precision a p) →
    |W x-W y| ≤ exp (-20*p)

lemma second (ha : 10^6 ≤ a) (hp : 1 ≤ p) (hd : ∀ x, |d x| ≤ exp (2*p))
    (ht : First a p d Z T) :
    ∃ Λ W, Witness a p d Λ W := by
  have hw (χ) (hχ : χ ∈ retainSet a p d Z) := (mem_filter.mp hχ).2
  obtain ⟨Λ,hs,hl,hc⟩ := chang ht.live ht.cost ha hp (fun χ h => (hw χ h).2)
  obtain ⟨r,hr,hu,hb⟩ := fine_choice ha hp hl
  let V := repeatAvg Z T (DB.passes a p)
  have hv : Capped V 1 := repeat_cap ht.live ht.cap _
  have hz := ball_ne Λ hr.pos.le
  have he := recover_gain ha hp hz hd ht (fun _ h => (spanned hc h hr.pos).trans hb)
  refine ⟨Λ,blend (ball Λ r) V,hl,fun χ h => (hw χ (hs h)).1,repeat_cap hz hv 1,he,?_⟩
  intro x y hh
  have hy : x-y ∈ ball Λ (r/exp (30000*a*p)) := by
    apply mem_ball.mpr
    intro χ hχ
    rw [char_dist]
    exact (hh χ hχ).trans hu
  simpa only [add_sub_cancel] using blend_continuity hr (exp_pos _) (exp_pos _).le hv hy y

/-- Finite group form of the positive recovery in DB §1. -/
theorem witness (ha : 10^6 ≤ a) (hp : 1 ≤ p) (he : 0 < ε) (hs : ε ≤ 1/4)
    (ha' : 1 ≤ a*ε) (hf : Capped f (exp p)) (hh : ¬Coupled p ε f h) :
    ∃ Λ W, Witness a p (diff f ε h) Λ W := by
  obtain ⟨Z,T,ht⟩ := first ha hp he hs ha' hf.1 hh
  exact second ha hp (diff_cap he.le hs hp hf h) ht
end DB
end FourTerm
