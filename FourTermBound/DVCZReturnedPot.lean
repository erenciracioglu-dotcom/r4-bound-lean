module

public import FourTermBound.DVCZLocalMean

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

def weight (A C : Finset G) (b : ℝ) := pot (density A b) (density C b)

omit [Fintype G] [AddCommGroup G] in
lemma weight_nn (A C : Finset G) (b : ℝ) : 0 ≤ weight A C b := pot_nn _ _

omit [Fintype G] [AddCommGroup G] in
lemma weight_swap (A C : Finset G) (b : ℝ) : weight A C b = weight C A b := pot_swap _ _

omit [Fintype G] [AddCommGroup G] in
lemma density_pos (ha : A.Nonempty) (hb : 0 < b) : 0 < density A b :=
  div_pos (size_pos.mpr ha) hb

def ReturnedCost (P V A C : Finset G) (b w : ℝ) :=
  ∀ s, av P (fun x => pot (localD V A x) (localD V C (s-x))) ≤ w * weight A C b

lemma cost_one (ha : Covers P A V) (hv : V.Nonempty) (hA : A.Nonempty)
    (hC : C.Nonempty) (hb : 0 < b) (hP : b ≤ size P) : ReturnedCost P V A C b 1 := by
  intro s
  rw [one_mul]
  apply average_pot (size_pos.mp (hb.trans_le hP)) (density_pos hA hb) (density_pos hC hb)
    (fun _ _ => local_nn _ _ _) (fun _ _ => local_nn _ _ _)
  · rw [avg_local ha hv]
    exact density_anti _ hb hP
  exact (avg_reflect hv C P s).trans (density_anti _ hb hP)

lemma cost_strict (ha : Covers P A V) (hv : V.Nonempty) (hA : A.Nonempty)
    (hC : C.Nonempty) (hb : 0 < b) (hP : b ≤ size P)
    (hl : Lifted A V b r m) (hm : 1 ≤ M) (hc : ∀ x, localD V A x / density A b ≤ M)
    (hh : h*(4*M) ≤ 1) (hh' : 0 ≤ h)
    (hd : (1+d)*size P ≤ (1+1/(200*m))*b) :
    ReturnedCost P V A C b (1-h*d/4) := by
  intro s
  have hp := size_pos.mp (hb.trans_le hP)
  apply average_strict hp (density_pos hA hb) (density_pos hC hb)
    (fun _ _ => local_nn _ _ _) (fun _ _ => local_nn _ _ _) _ _ hm (fun x _ => hc x)
    hh hh' (hl.variance ha hp hb hd)
  · rw [avg_local ha hv]
    exact density_anti _ hb hP
  exact (avg_reflect hv C P s).trans (density_anti _ hb hP)

lemma returned_pot (h : ReturnedCost P V A C b w) (μ : Law G) (hf : 0 ≤ E)
    (hh : ∀ x s, node (piece V A x) (piece V C (s-x)) (size V) (moved F s) ≤
      E*weight (piece V A x) (piece V C (s-x)) (size V)) :
    returned μ P V A C F ≤ E * (w * weight A C b) := by
  rw [returned,← Law.swap_avg μ P (fun s x =>
    node (piece V A x) (piece V C (s-x)) (size V) (moved F s))]
  apply Law.bound
  intro s
  apply le_trans (avg_mono (s:=P) (fun x _ => hh x s))
  rw [mul_avg]
  exact mul_le_mul_of_nonneg_left (h s) hf

end CZ
end FourTerm
