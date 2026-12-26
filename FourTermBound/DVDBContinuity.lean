module

public import FourTermBound.DVDBBlend
public import FourTermBound.DVCZFine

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

omit [Fintype G] [AddCommGroup G] in
lemma mass_increase (hu : U ⊆ Z) (hf : ∀ x, f x ≤ 1) :
    ∑ x ∈ Z, f x ≤ ∑ x ∈ U, f x + (size Z - size U) := by
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun x => 1-f x) hu
    (fun x _ _ => sub_nonneg.mpr (hf x))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  unfold ShiftRoth.size
  linarith only [hs]

lemma compare_ball (hr : Fine Γ r H ρ) (hh : 0 < H) (hs : 0 ≤ ρ)
    (hf : Capped f 1) (hy : y ∈ ball Γ (r/H)) (x : G) :
    blend (ball Γ r) f (x+y) - blend (ball Γ r) f x ≤ ρ := by
  let B := ball Γ r
  let V := ball Γ (r+r/H)
  have hb : 0 < size B := size_pos.mpr (ball_ne _ hr.pos.le)
  have hu : B ⊆ V := ball_mono _ (le_add_of_nonneg_right (div_nonneg hr.pos.le hh.le))
  have hv : size V ≤ (1+ρ)*size B := hr.reg.trans
    (mul_le_mul_of_nonneg_left (size_mono (ball_mono _
      (sub_le_self r (div_nonneg hr.pos.le hh.le)))) (by positivity))
  have h₁ : ∑ z ∈ B, f (x+y-z) ≤ ∑ z ∈ V, f (x-z) := by
    let e := fun z : G => z-y
    have he : Function.Injective e := fun _ _ h => sub_left_inj.mp h
    have hc : B.image e ⊆ V := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact ball_sub ha hy le_rfl
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun z => f (x-z)) hc
      (fun _ _ _ => hf.1 _))
    rw [sum_image he.injOn]
    exact (sum_congr rfl (fun _ _ => congrArg f (by unfold e; abel))).le
  have h₂ := mass_increase hu (f:=fun z => f (x-z)) (fun _ => hf.2 _)
  rw [blend,blend,ShiftRoth.avg,ShiftRoth.avg,← sub_div,div_le_iff₀ hb]
  change (∑ z ∈ B, f (x+y-z)) - (∑ z ∈ B, f (x-z)) ≤ ρ * size B
  linarith only [h₁,h₂,hv]

lemma blend_continuity (hr : Fine Γ r H ρ) (hh : 0 < H) (hs : 0 ≤ ρ)
    (hf : Capped f 1) (hy : y ∈ ball Γ (r/H)) (x : G) :
    |blend (ball Γ r) f (x+y) - blend (ball Γ r) f x| ≤ ρ := by
  apply abs_sub_le_iff.mpr
  refine ⟨compare_ball hr hh hs hf hy x,?_⟩
  have hn : -y ∈ ball Γ (r/H) := by
    rw [← dist_mem (div_nonneg hr.pos.le hh.le),CZ.dist_neg]
    exact (dist_mem (div_nonneg hr.pos.le hh.le)).mpr hy
  simpa only [add_neg_cancel_right] using compare_ball hr hh hs hf hn (x+y)
end DB
end FourTerm
