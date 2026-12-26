module

public import FourTermBound.DVCross

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

lemma linear_smul (L : Fin n → Pt m) (u : ℤ) (x : Pt m) :
    linear L (u • x) = u • linear L x := by
  ext i
  simp only [linear,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma annihilator (hp : p.Prime) (h : n < m) (L : Fin n → Pt m) :
    ∃ b, ¬ Matches p b 0 ∧ Matches p (linear L b) 0 := by
  let f (x : Pt m) := rems p (linear L x)
  have hh : (cube n p).card < (cube m p).card := by
    rw [cube_card,cube_card]
    exact Nat.pow_lt_pow_right hp.one_lt h
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh
    (f:=f) (fun _ _ => rems_mem hp.pos _)
  refine ⟨x-y,fun hb => hne (cube_unique hx hy (Matches.zero_iff.mp hb)),?_⟩
  rw [linear_sub,Matches.zero_iff]
  exact (matches_iff p _ _).mpr he

lemma square_injective {L : Form m} (hp : 0 < q) (h : Onto L q)
    {x y : Pt m} (he : Matches q (linear L x) (linear L y)) : Matches q x y := by
  let f (x : Pt m) := rems q (linear L x)
  have hi (x : Pt m) : f (rems q x) = f x :=
    (matches_iff q _ _).mp ((match_rems _ _).linear L)
  have hs : cube m q ⊆ (cube m q).image f := by
    intro z hz
    obtain ⟨t,ht⟩ := h z
    exact mem_image.mpr ⟨rems q t,rems_mem hp _,(hi t).trans
      (((matches_iff _ _ _).mp ht).trans (fixed hz))⟩
  have hf : Set.InjOn f (cube m q) := card_image_iff.mp (le_antisymm card_image_le (card_le_card hs))
  exact (matches_iff q _ _).mpr (hf (rems_mem hp _) (rems_mem hp _)
    ((hi x).trans (((matches_iff _ _ _).mp he).trans (hi y).symm)))

theorem visible_pos (hp : p.Prime) {L : Form m} (h : Onto L p)
    {y : Pt m} (hy : ¬ Matches p y 0) : 0 < (visible p L y).card := by
  by_contra! he
  have hn : Matches p (linear L y) 0 := by
    rw [Matches.zero_iff]
    intro i
    change (p:ℤ) ∣ pairing (L i) y
    by_contra hi
    exact he.not_gt (card_pos.mpr ⟨i,visible_iff.mpr hi⟩)
  exact hy (square_injective hp.pos h (by simpa only [show linear L 0 = 0 by ext; simp [linear]] using hn))

end CY
end FourTerm
