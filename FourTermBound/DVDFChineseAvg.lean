module

public import FourTermBound.DVDFRepresent
public import FourTermBound.DVDFBoundsNear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

lemma lift_pair (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r)
    {f g : Pt n → ℝ} (hf : Cyclic q f) (hg : Cyclic r g) :
    avg (cube n (q*r)) (fun z => f z*g z) =
      avg (cube n q) f * avg (cube n r) g := by
  let atlas (z : Pt n) := (rems q z,rems r z)
  have hi : Set.InjOn atlas (cube n (q*r)) := by
    intro a ha b hb he
    exact cube_unique ha hb (merge_match hc ((matches_iff _ _ _).mpr (congrArg Prod.fst he))
      ((matches_iff _ _ _).mpr (congrArg Prod.snd he)))
  have him : (cube n (q*r)).image atlas = cube n q ×ˢ cube n r := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun z _ =>
      mem_product.mpr ⟨rems_mem hq _,rems_mem hr _⟩)
    rw [card_image_of_injOn hi,card_product,cube_card,cube_card,cube_card,mul_pow]
  let F (y : Pt n × Pt n) := f y.1 * g y.2
  apply (avg.congr (g:=fun z => F (atlas z)) (fun z _ =>
    congrArg₂ (· * ·) (hf _ _ (match_rems _ z).symm) (hg _ _ (match_rems _ z).symm))).trans
  have he : avg (cube n (q*r)) (fun z => F (atlas z)) = avg (cube n q ×ˢ cube n r) F := by
    rw [← him,avg,avg,card_image_of_injOn hi,sum_image hi]
  rw [he,avg_pair]
  simp only [F,avg.mul,avg.mul_right]

lemma System.pieces (h : System L) {f : β → Pt n → ℝ}
    (hf : ∀ i, Cyclic (L i) (f i)) (t : Finset β) :
    avg (cube n (period L t)) (fun z => ∏ i ∈ t, f i z) =
      ∏ i ∈ t, avg (cube n (L i)) (f i) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty,avg.const (cube_nonempty n (h.period_pos ∅))]
  | @insert i t hi ih =>
    have he : Cyclic (period L t) (fun z => ∏ j ∈ t, f j z) :=
      fun x y hm => prod_congr rfl fun j hj => hf j _ _ (hm.mod (dvd_prod_of_mem L hj))
    have hp : period L (insert i t) = L i * period L t := prod_insert hi
    simp only [hp,prod_insert hi]
    rw [lift_pair (h.pos i) (h.period_pos t) (h.coprime hi) (hf i) he,ih]

end DF.Residues
end FourTerm
