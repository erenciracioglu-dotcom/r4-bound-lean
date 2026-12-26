module

public import FourTermBound.DVDFSelectedMass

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

theorem Frame.pieces (h : Frame P B (j+1)) (hp : Coupled P) (hr : B^16 ≤ P.r)
    (hc : Budget B c l) (ha : Bench P.μ P.m P.X a d P.s B c l v) (hb : admissible P.n b) :
    P.compare a d b c l ≤ 55*exp (-(10*B)) := by
  have he := (h.path.peel P.s hb).bound
    (J:=fun b => P.compare a d b c l) (C:=15*exp (-(20*B))) (R:=25*exp (-(10*B)))
    (by positivity) (fun b => hp.lists.split_path a d b c l)
    (fun _ => h.stopped hc ha) (fun _ _ _ => h.piece_bound hp hr hc ha)
  have hB := h.path.large
  have hw := h.path.mass_cap P.y (fun q hq => (hb q hq).2)
  linarith only [he,mul_le_mul_of_nonneg_left hw (exp_pos (-(20*B))).le,
    exp_monotone (show -(20*B) ≤ -(10*B) by linarith only [hB])]

lemma leaf_price (hb : 100 ≤ B) :
    55*exp (-(10*B))+5*exp (-(B^16)/4) ≤ exp (-(8*B)) := by
  have he : exp (-(B^16)/4) ≤ exp (-(10*B)) := by
    apply exp_monotone
    nlinarith only [hb,pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb])
      (by decide : (2:ℕ) ≤ 16)]
  apply le_trans _ (show exp (2*B)*exp (-(10*B)) ≤ exp (-(8*B)) from by
    rw [← exp_add,exp_le_exp]; linarith)
  linarith only [he,mul_le_mul_of_nonneg_right
    (show 60 ≤ exp (2*B) by linarith only [hb,add_one_le_exp (2*B)]) (exp_pos (-(10*B))).le]

/-- A leaf in the original comparison. The labels in t include those
without a useful contraction. All free labels must contract. -/
theorem Coupled.leaf (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hr : B^16 ≤ P.r)
    (ha : admissible P.m a) (hd : admissible P.m d) (hb : admissible P.n b)
    (hc : Budget B c l)
    (hf : ∀ y, (∀ i ∈ t, y i ∈ (P.ν i).atoms) → Frame (P.cut t w y) B (k+1))
    (hz : Bench (pin P.μ t w) (restricted P.m P.μ P.X t w) P.X a d (P.s \ t) B c l v) :
    P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) b c l ≤ exp (-(8*B)) := by
  apply le_trans _ (leaf_price hp.large)
  apply h.from_paths (k:=k+1) hp hn ht hk hw hr ha hd hb hc
  intro y hy
  exact ⟨hf y hy,(hf y hy).pieces (h.cut _ _ _) hr hc hz hb⟩


end Link
end DF.Tensor
end FourTerm
