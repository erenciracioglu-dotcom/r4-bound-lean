module

public import FourTermBound.DVDASeparateInt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

def band (p q : ℕ) : Finset (ZMod p) :=
  (Icc (-(↑(p/q):ℤ)) (↑(p/q):ℤ)).image (fun x : ℤ => (x:ZMod p))

lemma band_card (p q : ℕ) : (band p q).card ≤ 2*(p/q)+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

lemma band_cost (hm : 0 < p) (hq : q = 16*m) (hp : q ≤ p) :
    m*(2*(p/q)+1) < p := by
  have ht := Nat.div_mul_le_self p q
  rw [hq] at hp ht ⊢
  linarith only [ht,hp,hm]

lemma avoids [Fact (Nat.Prime p)] (hq : q = 16*T.card) (hp : q ≤ p)
    (hl : ∀ z ∈ T, z ≠ 0 → (L z:ZMod p) ≠ 0) :
    ∃ a : ZMod p, ∀ z ∈ T, z ≠ 0 → a*(L z:ZMod p) ∉ band p q := by
  let U := fun z => (band p q).image (fun x => x / (L z:ZMod p))
  have hh : (T.biUnion U).card < (univ : Finset (ZMod p)).card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum (s:=T) (fun z _ => (show (U z).card ≤ (band p q).card from
      card_image_le).trans (band_card p q))).trans_lt
    rw [sum_const,smul_eq_mul,card_univ,ZMod.card]
    exact band_cost (Nat.pos_of_ne_zero (NeZero.ne p)) hq hp
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨a,fun z hz hn he => ha (mem_biUnion.mpr ⟨_,hz,?_⟩)⟩
  exact mem_image.mpr ⟨_,he,mul_div_cancel_right₀ a (hl z hz hn)⟩

lemma small_band {z : ℤ} (hq : 0 < q) (hz : |(z:ℝ)| * q < p) :
    (z:ZMod p) ∈ band p q := by
  have hs : z.natAbs*q ≤ p := by
    have he : |z| * (q:ℤ) ≤ p := by exact_mod_cast hz.le
    rw [← Int.natCast_natAbs] at he
    exact_mod_cast he
  have ht := (Nat.le_div_iff_mul_le hq).mpr hs
  exact mem_image.mpr ⟨z,mem_Icc.mpr (by omega),rfl⟩

end DA.Model
end FourTerm
