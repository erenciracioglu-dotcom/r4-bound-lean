module

public import FourTermBound.DVReadPolar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ ι : Type} {n : ℕ} {a c : κ → ℤ}

namespace SplitWeight

lemma lin (a c : κ → ℤ) (L : Panel n κ →+ ℝ) (l : ℝ) :
    SplitWeight a c (fun X => wave (L X+l)) := by
  intro i j X
  refine ⟨fun y => wave (L (X+stepRow i a y)+l),fun z => wave (L (stepRow j c z)),
    fun _ => (wave.norm _).le,fun _ => (wave.norm _).le,?_⟩
  intro y z
  dsimp only
  rw [map_add,add_right_comm,wave.add]

lemma mul {F G : Panel n κ → ℂ} (hf : SplitWeight a c F) (hg : SplitWeight a c G) :
    SplitWeight a c (fun X => F X * G X) := by
  intro i j X
  obtain ⟨α,β,hα,hβ,h⟩ := hf i j X
  obtain ⟨u,v,hu,hv,e⟩ := hg i j X
  refine ⟨fun y => α y * u y,fun z => β z * v z,?_,?_,?_⟩
  · intro y
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu y)).trans (hα y)
  · intro z
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv z)).trans (hβ z)
  intro y z
  dsimp only
  rw [h,e]
  ring

lemma prod (s : Finset ι) (F : ι → Panel n κ → ℂ) (h : ∀ t ∈ s, SplitWeight a c (F t)) :
    SplitWeight a c (fun X => ∏ t ∈ s, F t X) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j X
    exact ⟨fun _ => 1,fun _ => 1,by simp,by simp,by simp⟩
  | @insert t s ht ih =>
    simp only [prod_insert ht]
    exact mul (h t (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

variable [Fintype κ] {w : κ → ℤ}

lemma site (hw : dotInt a w = 0 ∨ dotInt c w = 0) (Y : Panel n κ) (g : Pt n → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    SplitWeight a c (fun X => g (mulPt (X+Y) w)) := by
  intro i j X
  rcases hw with ha|hc
  · refine ⟨fun _ => 1,fun z => g (mulPt (X+stepRow j c z+Y) w),by simp,fun _ => hg _,?_⟩
    intro y z
    simp only [mulPt_add,mulPt_step i y ha,add_zero,one_mul]
  · refine ⟨fun y => g (mulPt (X+stepRow i a y+Y) w),fun _ => 1,fun _ => hg _,by simp,?_⟩
    intro y z
    simp only [mulPt_add,mulPt_step j z hc,add_zero,mul_one]

end SplitWeight

def observation [Fintype κ] (s : Finset ι) (w : ι → κ → ℤ) (g : ι → Pt n → ℂ)
    (L : Panel n κ →+ ℝ) (l : ℝ) (Y X : Panel n κ) :=
  wave (L X+l) * ∏ t ∈ s, g t (mulPt (X+Y) (w t))

lemma observation_bound [Fintype κ] (s : Finset ι) (w : ι → κ → ℤ) (g : ι → Pt n → ℂ)
    (L : Panel n κ →+ ℝ) (l : ℝ) (Y X : Panel n κ) (hg : ∀ t ∈ s, ∀ x, ‖g t x‖ ≤ 1) :
    ‖observation s w g L l Y X‖ ≤ 1 := by
  rw [observation,norm_mul,wave.norm,one_mul,norm_prod]
  apply le_trans (b := ∏ _t ∈ s, (1:ℝ)) _ (by simp)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [prod_insert ht,prod_insert ht]
    exact mul_le_mul (hg t (mem_insert_self _ _) _) (ih (fun i hi => hg i (mem_insert_of_mem hi)))
      (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one

lemma observation_split [Fintype κ] (s : Finset ι) (w : ι → κ → ℤ) (g : ι → Pt n → ℂ)
    (L : Panel n κ →+ ℝ) (l : ℝ) (Y : Panel n κ) (hg : ∀ t ∈ s, ∀ x, ‖g t x‖ ≤ 1)
    (hw : ∀ t ∈ s, dotInt a (w t) = 0 ∨ dotInt c (w t) = 0) :
    SplitWeight a c (observation s w g L l Y) :=
  (SplitWeight.lin a c L l).mul (SplitWeight.prod s (fun t X => g t (mulPt (X+Y) (w t)))
    (fun t ht => SplitWeight.site (hw t ht) Y (g t) (hg t ht)))

end DM
end FourTerm
