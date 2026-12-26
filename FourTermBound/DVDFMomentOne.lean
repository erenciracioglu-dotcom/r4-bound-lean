module

public import FourTermBound.DVDFMomentRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ γ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
  {μ : β → Measure α} {F : (κ → β × α) → ℝ} {M : ℝ} {z : β → α}

variable [Fintype γ] [DecidableEq γ]
  {p : γ × κ → β} {ρ : γ × κ → γ × κ}

def occupied (ρ : γ × κ → γ × κ) (i : γ) :=
  univ.image (row (block ρ) i)

structure Valid (ρ : γ × κ → γ × κ) : Prop where
  inj : ∀ i, Injective (row (block ρ) i)
  used : Many univ univ (occupied ρ)

lemma Centered.valid (h : Centered μ F) (he : readout μ z (copies F) p ≠ 0)
    (hp : pattern p = ρ) : Valid ρ := by
  subst ρ
  constructor
  · intro i j k hj
    apply h.distinct he i
    exact (match_pattern p (i,j) (i,k)).mp (congrArg Subtype.val hj)
  intro a _
  obtain ⟨⟨i,j⟩,rfl⟩ := covers (pattern p) a
  obtain ⟨k,hk,l,hl⟩ := h.another he i j
  refine ⟨i,mem_univ _,k,mem_univ _,hk.symm,mem_image_of_mem _ (mem_univ j),?_⟩
  exact mem_image.mpr ⟨l,mem_univ _,Subtype.ext ((match_pattern p (k,l) (i,j)).mpr hl)⟩

def SectionCap (μ : β → Measure α) (F : (κ → β × α) → ℝ) (M : ℝ) :=
  Sections (fun _ => bundle μ) univ (fun w => |F w|) M

lemma Valid.bound (h : Valid ρ) (hs : SectionCap μ F M) (hM : 0 ≤ M)
    (w : ↥(blocks ρ) → β × α) :
    total (fun _ => bundle μ) univ (fun v => |copies F (v ∘ block ρ)|) w ≤
      M ^ Fintype.card γ := by
  simp only [copies,abs_prod]
  have hr (i : γ) : Sections (fun _ => bundle μ) (occupied ρ i)
      (fun v => |F (row (v ∘ block ρ) i)|) M :=
    Sections.relabel (μ:=fun _ => bundle μ) (h.inj i) hs
  exact contract (fun i _ => hr i) hM h.used w

lemma estimate_one (hn : Normal μ) (h : Centered μ F) (hs : SectionCap μ F M) (hM : 0 ≤ M)
    (ρ : γ × κ → γ × κ) (z : β → α) :
    ∑ p ∈ group β ρ, readout μ z (copies F) p ≤ M ^ Fintype.card γ := by
  by_cases ht : ∃ p ∈ group β ρ, readout μ z (copies F) p ≠ 0
  · obtain ⟨p,hp,he⟩ := ht
    have hv := h.valid he (group_mem.mp hp)
    let v := labels ρ p
    let w := join v (z ∘ v)
    apply le_trans _ (hv.bound hs hM w)
    apply le_trans _ (pattern_bound hn (W:=fun a => |copies F a|) (fun _ => abs_nonneg _) ρ z w)
    exact sum_le_sum fun p _ => mono μ _ (fun _ => le_abs_self _) _
  push Not at ht
  rw [sum_eq_zero ht]
  exact pow_nonneg hM _

end DF.Tensor
end FourTerm
