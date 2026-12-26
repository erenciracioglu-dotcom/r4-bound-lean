module

public import FourTermBound.DVMenuKeys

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

namespace Menu
variable {x r H y : ℝ} {M : ℕ}


open DQ
variable {q k : ℕ}


variable {F : Test d k} {a₁ : Pt n → ℝ} {Y : Finset (Pt n → Vec d × Vec k)}

def lower (x a t : ℝ) := max 0 (1 + a*t - DI.threshold x/16)
def entry (x H : ℝ) (F : Test d k) (a : Pt n → ℝ)
    (j : Key d k) (Y : Pt n → Vec d × Vec k) (i : Pt n) :=
  lower x (a i) (read F H j (Y i))
def book (x H : ℝ) (F : Test d k) (a : Pt n → ℝ) (Y : Finset (Pt n → Vec d × Vec k)) :=
  insert (fun _ => 1) ((keys d k H ×ˢ Y).image fun u => entry x H F a u.1 u.2)

lemma prod_bound {a t : ℝ} (ha : |a| ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    |a*t| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg a) ht.2).trans ha

lemma bounds {a t : ℝ} (ha : |a| ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ lower x a t ∧ lower x a t ≤ 2 := by
  have hp : 0 < DI.threshold x := exp_pos _
  exact ⟨le_max_left _ _,max_le (by norm_num)
    (by linarith only [(abs_le.mp (prod_bound ha ht)).2,hp])⟩

lemma approximate {a t s : ℝ} (ha : |a| ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (he : |t-s| ≤ DI.threshold x/16) :
    lower x a s ≤ 1+a*t ∧ 1+a*t ≤ lower x a s + DI.threshold x/8 := by
  have hu : |a*(t-s)| ≤ DI.threshold x/16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans he
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  refine ⟨max_le ?_ ?_,?_⟩
  · linarith only [(abs_le.mp (prod_bound ha ht)).1]
  · linarith only [hl]
  linarith only [hr,show 1 + a*s - DI.threshold x/16 ≤ lower x a s from le_max_right _ _]

lemma entry_in {j : Key d k} (hj : j ∈ keys d k H)
    {m : Pt n → Vec d × Vec k} (hm : m ∈ Y) :
    entry x H F a₁ j m ∈ book x H F a₁ Y :=
  mem_insert_of_mem (mem_image.mpr ⟨(j,m),mem_product.mpr ⟨hj,hm⟩,rfl⟩)

lemma book_bounds {c : Pt n → ℝ} (hc : c ∈ book x H F a₁ Y) {i : Pt n}
    (ha : |a₁ i| ≤ 1) : 0 ≤ c i ∧ c i ≤ 2 := by
  rcases mem_insert.mp hc with rfl | hc
  · norm_num
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact bounds ha (read_bound _ _ _ _)

end Menu
end DN
end FourTerm
