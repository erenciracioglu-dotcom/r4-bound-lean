module

public import FourTermBound.DVDFAllPieces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

variable {s u : Finset β} {i : β}

/-- Before any labels have been fixed. Some labels need not contract. -/
structure Initial (P : Link Ω Ξ β α δ) (B : ℝ) : Prop where
  site : Precision P.μ P.m P.X B 2
  path : Precision P.ν P.n P.Y B 2
  joint : Coupled P
  lower : B^16 ≤ P.r
  upper : (P.r:ℝ) ≤ 2*B^16

def Free (P : Link Ω Ξ β α δ) (B : ℝ) (t : Finset β) :=
  ∀ i ∈ P.s \ t, Contracts (P.μ i) (P.ν i) (P.K i) ((B^16)⁻¹)

theorem Initial.frame (h : Initial P B) (hf : Free P B t) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
    Frame (P.cut t w y) B 1 := by
  have hB := h.site.large
  have hr := hk.trans (pow_le_pow_right₀ (show 1 ≤ B by linarith only [hB])
    (by decide : (13:ℕ) ≤ 15))
  have he := h.joint.lists.cut t w y
  refine ⟨h.site.fix (j:=1) hr hw,h.path.fix (j:=1) hr hy,?_,h.upper,he.inj,he.unique⟩
  intro i hi
  have hh := (mem_sdiff.mp hi).2
  simp only [cut,pin,hh,ite_false]
  exact hf i hi

def goal (P : Link Ω Ξ β α δ) (a d : Ω → ℝ) (b : Ξ → ℝ) (B c l : ℝ)
    (t : Finset β) (w : β → α) :=
  P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) b c l ≤ exp (-(8*B))

theorem Initial.leaf (h : Initial P B) (hf : Free P B t) (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hb : admissible P.n b) (hc : Budget B c l)
    (hz : Bench (pin P.μ t w) (restricted P.m P.μ P.X t w) P.X a d (P.s \ t) B c l v) :
    P.goal a d b B c l t w :=
  h.joint.leaf (k:=0) h.site h.path.full ht hk hw h.lower hz.first hz.second hb hc
    (fun _ hy => h.frame hf hk hw hy) hz


end Link
end DF.Tensor
end FourTerm
