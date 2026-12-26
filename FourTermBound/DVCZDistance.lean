module

public import FourTermBound.DVDCAffineLift
public import FourTermBound.AEBall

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

def peak {ι : Type} (s : Finset ι) (f : ι → ℝ) :=
  (insert 0 (s.image f)).sup' (by simp) id

section
variable {ι : Type} {s : Finset ι} {f g : ι → ℝ}

lemma peak_iff : peak s f ≤ r ↔ 0 ≤ r ∧ ∀ i ∈ s, f i ≤ r := by
  simp [peak,Finset.sup'_le_iff]

lemma peak_nn (s : Finset ι) (f : ι → ℝ) : 0 ≤ peak s f :=
  (peak_iff.mp le_rfl).1

lemma peak_lo {i : ι} (hi : i ∈ s) : f i ≤ peak s f :=
  (peak_iff.mp le_rfl).2 i hi

lemma peak_cmp (hu : 0 ≤ u) (h : ∀ i ∈ s, f i ≤ g i + u) : peak s f ≤ peak s g + u :=
  peak_iff.mpr ⟨add_nonneg (peak_nn _ _) hu,fun i hi =>
    (h i hi).trans (add_le_add_left (peak_lo hi) u)⟩

lemma peak_abs (hu : 0 ≤ u) (h : ∀ i ∈ s, |f i - g i| ≤ u) :
    |peak s f - peak s g| ≤ u := by
  apply abs_sub_le_iff.mpr
  constructor <;> rw [sub_le_iff_le_add'] <;> apply peak_cmp hu <;> intro i hi <;>
    linarith only [(abs_le.mp (h i hi)).1,(abs_le.mp (h i hi)).2]
end

def dist (Γ : Finset (CharG G)) (x : G) := peak Γ (fun χ => ‖χ x-1‖)

lemma dist_mem {x : G} (hr : 0 ≤ r) : dist Γ x ≤ r ↔ x ∈ ball Γ r := by
  rw [dist,peak_iff,mem_ball,and_iff_right hr]
  rfl

lemma dist_add (Γ : Finset (CharG G)) (x y : G) :
    dist Γ (x+y) ≤ dist Γ x + dist Γ y := by
  have hx : 0 ≤ dist Γ x := peak_nn _ _
  have hy : 0 ≤ dist Γ y := peak_nn _ _
  have hx' : x ∈ ball Γ (dist Γ x) := (dist_mem hx).mp le_rfl
  have hy' : y ∈ ball Γ (dist Γ y) := (dist_mem hy).mp le_rfl
  exact (dist_mem (add_nonneg hx hy)).mpr (ball_add hx' hy' le_rfl)

lemma dist_neg (Γ : Finset (CharG G)) (x : G) : dist Γ (-x) = dist Γ x := by
  have he (χ : CharG G) : ‖χ (-x)-1‖ = ‖χ x-1‖ := by
    simpa only [zero_sub,χ.map_zero_eq_one,norm_sub_rev (1:ℂ)] using char_dist χ 0 x
  simp only [dist,he]

end CZ
end FourTerm
