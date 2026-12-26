module

public import FourTermBound.DVDNRootDraw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

def central (p : ℕ) (I : Box) (f : Pt I.n → ℝ) (i : Pt I.n) :=
  if interior p I i then f i else 0

namespace Chart
variable (A : Chart p w U) (call : Call p C δ w t I f U)
variable {g : Pt I.n → ℝ} (hg : ∀ i ∈ I.sites, 0 ≤ g i)

include hg call in
theorem root_upper (R : Spatial A) {z : Pt A.total} (hz : z ∈ A.box.sites) :
    avg A.roots (fun x => g (x + A.tailSite R.inputs z)) ≤
      (1+overhead p I.n) * avg I.sites g := by
  let h := A.tailSite R.inputs z
  have he : (∑ x ∈ A.roots, g (x+h)) ≤ ∑ i ∈ I.sites, g i := by
    apply sum_le_sum_of_injOn (fun x => x+h) (fun _ _ _ _ he => add_right_cancel he)
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact A.reset_support R hx hz
    · exact fun _ _ => le_rfl
    · exact fun i hi _ => hg i hi
  have hr : 0 < (A.roots.card:ℝ) := by exact_mod_cast card_pos.mpr (A.roots_pos call)
  have hi : 0 < (I.sites.card:ℝ) := by exact_mod_cast I.card_pos
  rw [avg,avg,← mul_div_assoc,div_le_div_iff₀ hr hi]
  apply (mul_le_mul_of_nonneg_right he hi.le).trans
  rw [mul_comm (1+overhead p I.n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.root_cap call) (sum_nonneg hg)

include hg call in
theorem root_lower (R : Spatial A) {z : Pt A.total} (hz : z ∈ A.box.sites) :
    avg I.sites (central p I g) ≤ avg A.roots (fun x => g (x + A.tailSite R.inputs z)) := by
  let h := A.tailSite R.inputs z
  have he : (∑ i ∈ I.sites, central p I g i) ≤ ∑ x ∈ A.roots, g (x+h) := by
    simp only [central,← sum_filter]
    apply sum_le_sum_of_injOn (fun y => y-h) (fun _ _ _ _ he => sub_left_inj.mp he)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact A.interior_present R hz (mem_filter.mp hy).2
    · intro y _
      simp
    · exact fun x hx _ => hg _ (A.reset_support R hx hz)
  have hr : 0 < (A.roots.card:ℝ) := by exact_mod_cast card_pos.mpr (A.roots_pos call)
  rw [avg,avg]
  apply (div_le_div_of_nonneg_right he (by positivity)).trans
  exact div_le_div_of_nonneg_left
    (sum_nonneg fun x hx => hg _ (A.reset_support R hx hz)) hr
    (Nat.cast_le.mpr (card_le_card A.roots_small))

end Chart
end DN
end FourTerm
