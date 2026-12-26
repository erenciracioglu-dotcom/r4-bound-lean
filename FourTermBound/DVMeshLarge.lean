module

public import FourTermBound.DVMeshResidue
public import FourTermBound.DVDDParity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

open DD.Binary
variable {G : Type} [Fintype G] {φ : Pt n → G}

def samples (L : Vec n) (s : ℝ) : Finset (Pt n) :=
  Fintype.piFinset fun i => Icc (0:ℤ) ⌊s*L i⌋

lemma samples_at (hp : p ∈ samples L s) (i) : 0 ≤ (p i:ℝ) ∧ (p i:ℝ) ≤ s*L i := by
  have hh := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
  exact ⟨by exact_mod_cast hh.1,le_trans (by exact_mod_cast hh.2 :
    (p i:ℝ) ≤ (⌊s*L i⌋:ℝ)) (Int.floor_le _)⟩

lemma many (hL : ∀ i, 0 < L i) (hs : 0 < s) :
    s^n*(∏ j, L j) ≤ ((samples L s).card:ℝ) := by
  have ht (j) : s*L j ≤ ((Icc (0:ℤ) ⌊s*L j⌋).card:ℝ) := by
    have h0 : (0:ℤ) ≤ ⌊s*L j⌋ := Int.floor_nonneg.mpr (mul_pos hs (hL _)).le
    rw [Int.card_Icc,sub_zero,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega),
      Int.cast_add,Int.cast_one]
    exact (Int.lt_floor_add_one _).le
  rw [samples,Fintype.card_piFinset,Nat.cast_prod]
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (fun i _ => (mul_pos hs (hL i)).le) (fun i _ => ht i)

lemma large_class (φ : Pt n → G) {S : Finset (Pt n)} (hs : S.Nonempty) :
    ∃ U ⊆ S, U.Nonempty ∧ (∀ p ∈ U, ∀ q ∈ U, φ p = φ q) ∧
      S.card ≤ U.card * Fintype.card G := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (S.image φ)
    (fun z => (S.filter fun x => φ x = z).card) (hs.image _)
  let U := S.filter fun x => φ x = z
  have hu (x) (hx : x ∈ U) : φ x = z := (mem_filter.mp hx).2
  refine ⟨U,filter_subset _ _,?_,fun p hp q hq => (hu p hp).trans (hu q hq).symm,?_⟩
  · obtain ⟨x,hx,ha⟩ := mem_image.mp hz
    exact ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
  exact (card_le_mul_card_image_of_maps_to (f:=φ) (fun x hx => mem_image_of_mem φ hx)
    U.card hm).trans (Nat.mul_le_mul_left U.card (card_le_univ _))

def band (A : Table n) (L : Vec n) (s : ℝ) (p : Pt n) (r : ℝ) :=
  Scale L (asReal (vecMul p A)) (s*r)

end DG.Mesh
end FourTerm
