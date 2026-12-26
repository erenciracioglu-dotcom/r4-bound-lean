module

public import FourTermBound.AIGlobal

@[expose] public section

noncomputable section
namespace FourTerm.DA
open Finset Real ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize.Levels
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
variable {G : Type} [Fintype G] [AddCommGroup G]
  {Γ Λ : Finset (CharG G)} {a b L r t u α s v : ℝ} {E A C X Y : Finset G}

def Sums (A : Finset G) (x : G) := ∃ y ∈ A, x-y ∈ A
def Four (A : Finset G) (x : G) := ∃ y, Sums A y ∧ Sums A (y+x)

def misses (A B : Finset G) := B.filter (fun x => ¬Sums A x)

omit [Fintype G] in
lemma no_sums {x : G} (hx : ¬Sums A x) (y : G) : mass A (x-y)*mass A y = 0 := by
  by_cases hy : y ∈ A
  · have hz : x-y ∉ A := fun h => hx ⟨_,hy,h⟩
    rw [mass,flag_zero hz,zero_div,zero_mul]
  unfold mass
  rw [flag_zero hy,zero_div,mul_zero]

lemma no_pairs (A C : Finset G) :
    ShiftRoth.avg (misses A C) (sumK (mass A)) = 0 := by
  unfold ShiftRoth.avg
  rw [sum_eq_zero,zero_div]
  intro x hx
  exact sum_eq_zero fun y _ => no_sums (mem_filter.mp hx).2 y

omit [Fintype G] in
lemma four_slice (E B : Finset G) (x y : G) (h : Four (slice E B x) y) : Four E y := by
  have hs (z) (hz : Sums (slice E B x) z) : Sums E (x+x+z) := by
    obtain ⟨v,hv,hw⟩ := hz
    refine ⟨x+v,(mem_filter.mp hv).2,?_⟩
    rw [show x+x+z-(x+v) = x+(z-v) by abel]
    exact (mem_filter.mp hw).2
  obtain ⟨z,hz,hw⟩ := h
  exact ⟨_,hs z hz,by rw [add_assoc (x+x)]; exact hs _ hw⟩

omit [Fintype G] in
lemma disjoint_sum_count (A B C : Finset G) (x : G) (hx : ¬Four A x)
    (hb : B ⊆ C) (hc : ∀ y ∈ B, y+x ∈ C) :
    2 * (size B - size (misses A B)) ≤ size C := by
  let T := B.filter (Sums A)
  let U := T.image (fun y => y+x)
  have htu : Disjoint T U := by
    rw [disjoint_left]
    intro z hz hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact hx ⟨_,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩
  have hu : U ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hc _ (mem_filter.mp hy).1
  have hcard := card_le_card (union_subset ((filter_subset (Sums A) B).trans hb) hu)
  rw [card_union_of_disjoint htu,show U.card = T.card from
    card_image_of_injective _ (fun _ _ he => add_right_cancel he)] at hcard
  have hs : T.card + (misses A B).card = B.card :=
    card_filter_add_card_filter_not (Sums A)
  have hn : size T + size (misses A B) = size B := by unfold size; exact_mod_cast hs
  have hm : size T + size T ≤ size C := by unfold size; exact_mod_cast hcard
  linarith only [hn,hm]

end FourTerm.DA
