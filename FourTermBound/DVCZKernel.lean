module

public import FourTermBound.DVCZDistance
public import FourTermBound.DVCZCircle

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

def radius (z : Vec m) := peak univ (fun i => ‖wave (z i)-1‖)

def flat (K w d : ℝ) := exp (-K*max (d-w) 0)

def kernel (Γ : Finset (CharG G)) (K w : ℝ) (x : G) :=
  flat K w (dist Γ x)

lemma flat_cap (hk : 0 ≤ K) (w d : ℝ) : flat K w d ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hk]) (le_max_right _ _))

lemma flat_log (hk : 0 ≤ K) (w x y : ℝ) :
    |log (flat K w x)-log (flat K w y)| ≤ K*|x-y| := by
  rw [flat,flat,log_exp,log_exp,← mul_sub,abs_mul,abs_neg,abs_of_nonneg hk]
  apply mul_le_mul_of_nonneg_left _ hk
  have h := abs_le.mp (le_refl |x-y|)
  have ht := abs_nonneg (x-y)
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    rcases le_total (y-w) 0 with hy|hy
    · rw [max_eq_right hy]
      linarith only [ht,le_max_right (x-w) (0:ℝ)]
    rw [max_eq_left hy]
    linarith only [h.1,le_max_left (x-w) (0:ℝ)]
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [h.2,le_max_left (y-w) (0:ℝ)])
    (by linarith only [ht,le_max_right (y-w) (0:ℝ)])

lemma radius_inc (hu : 0 ≤ u) (h : Bounded (z-v) u) :
    |radius z-radius v| ≤ 8*u := by
  apply peak_abs (by positivity)
  intro i _
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_right]
  exact (wave.variation _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))

lemma flat_control (hk : 0 ≤ K) (w : ℝ) :
    DC.LogControl (8*K) (fun z : Vec m => flat K w (radius z)) := by
  refine ⟨by positivity,fun _ => exp_pos _,fun _ => flat_cap hk w _,?_,?_⟩
  · intro z b
    simp only [radius,Pi.add_apply,asReal,wave.add,wave.integer,mul_one]
  intro x y r hr h
  exact (flat_log hk _ _ _).trans ((mul_le_mul_of_nonneg_left (radius_inc hr h) hk).trans_eq
    (by ring))

lemma peak_change {α β : Type} [Fintype α] (s : Finset β) (e : α → β)
    (h : ∀ i, e i ∈ s) (h' : ∀ j ∈ s, ∃ i, e i = j) (f : β → ℝ) :
    peak univ (fun i => f (e i)) = peak s f := by
  apply le_antisymm
  · exact peak_iff.mpr ⟨peak_nn s f,fun i _ => peak_lo (s:=s) (f:=f) (h i)⟩
  refine peak_iff.mpr ⟨peak_nn _ _,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ := h' j hj
  exact peak_lo (f:=fun l => f (e l)) (mem_univ i)

lemma radius_data (Γ : Finset (CharG G)) (x : G) : radius (data Γ x) = dist Γ x := by
  simp only [radius,value,dist]
  exact peak_change Γ (entry Γ) (entry_mem (Γ:=Γ)) (entry_onto (Γ:=Γ))
    (fun χ : CharG G => ‖χ x-1‖)

lemma torus (hk : 0 ≤ K) (w : ℝ) (hp : size Γ*log (2+p+size Γ+8*K) ≤ p) :
    DC.Torus p (kernel Γ K w) := by
  refine ⟨Γ.card,8*K,_,data Γ,hp,flat_control hk w,constant_step Γ,?_⟩
  exact funext fun x => by simp only [kernel,radius_data]

end CZ
end FourTerm
