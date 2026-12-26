module

public import FourTermBound.DVDGSpread
public import FourTermBound.DVAffineRoute

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

open Grid DI.Sample
variable {n m p d N D : ℕ} {I J : Box} {b R : ℝ}

def ratio (t : Finset β) (a : β → G) (x : G) :=
  (Fintype.card G:ℝ) * ((t.filter (fun z => a z = x)).card:ℝ) / t.card

omit [AddCommGroup G] in
lemma ratio_nn (t : Finset β) (a : β → G) (x : G) : 0 ≤ ratio t a x := by
  unfold ratio
  positivity

omit [AddCommGroup G] in
lemma distribute [Nonempty G] (t : Finset β) (a : β → G) (F : G → ℝ) :
    avg t (fun z => F (a z)) = avg univ (fun x => ratio t a x * F x) := by
  have he : ∑ z ∈ t, F (a z) =
      ∑ x, ((t.filter (fun z => a z = x)).card:ℝ) * F x := by
    rw [← sum_fiberwise_of_maps_to (s:=t) (t:=univ) (g:=a)
      (fun _ _ => mem_univ _) (fun z => F (a z))]
    apply sum_congr rfl
    intro x _
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun z hz => congrArg F (mem_filter.mp hz).2
  have hc : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg,he,ratio,card_univ,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  field_simp

variable {good : α → α → Prop}

lemma spread_of_ratio (hs : s.Nonempty) (ht : t.Nonempty) (hL : 0 ≤ L)
    (hb : ∀ i ∈ s, ((s.filter fun j => ¬ good i j).card:ℝ) ≤ δ*s.card)
    (he : ∀ i ∈ s, ∀ j ∈ s, good i j → ∀ x,
      ratio t (fun z => v z i - v z j) x ≤ L) :
    Spread s t v δ L := by
  let ρ (i j : α) (x : G) :=
    if good i j then ratio t (fun z => v z i-v z j) x else 0
  refine ⟨fun x => avg s (fun i => avg s fun j => ρ i j x),fun x => ⟨?_,?_⟩,?_⟩
  · apply avg.nonneg
    intro i _
    apply avg.nonneg
    intro j _
    unfold ρ
    split
    · exact ratio_nn _ _ _
    exact le_rfl
  · apply avg.bound hs
    intro i hi
    apply avg.bound hs
    intro j hj
    unfold ρ
    split
    · exact he i hi j hj (by assumption) _
    exact hL
  intro F hF
  simp only [← avg.mul_right]
  rw [avg.commute univ s,← avg.const hs δ,← avg.add]
  apply avg.mono
  intro i hi
  rw [avg.commute univ s]
  have hl : avg s (fun j => if ¬ good i j then (1:ℝ) else 0) ≤ δ := by
    rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr hs : (0:ℝ) < s.card)).mpr (hb i hi)
  apply le_trans _ (add_le_add_left hl _)
  rw [← avg.add]
  apply avg.mono
  intro j _
  by_cases hg : good i j
  · simp only [hg,not_true,ite_false,zero_add,ρ,ite_true]
    exact (distribute t (fun z => v z i-v z j) F).le
  simp only [hg,not_false_eq_true,ite_true,ρ,ite_false,zero_mul,avg.const univ_nonempty,add_zero]
  exact avg.bound ht fun _ _ => hF _

end DG
end FourTerm
