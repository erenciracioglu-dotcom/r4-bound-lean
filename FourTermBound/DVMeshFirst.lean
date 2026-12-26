module

public import FourTermBound.DVMeshFiber
public import FourTermBound.DVMeshParity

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

lemma first (hL : ∀ i, 0 < L i) (hh : Short A L) (hc : Classes A φ)
    (he : (Fintype.card G:ℝ) = |vol A|) :
    ∃ (Y : Table n) (ω : Vec n), Family A L Y ω ∧
      (∏ i, ω i)*(∏ j, L j) ≤ 4^n*|vol A| := by
  obtain ⟨s,hs,hr⟩ := room A hL
  obtain ⟨S,hn,hd,hv⟩ := fiber hL hs hc
  obtain ⟨Y,w,h,hp⟩ := full (band_halves A L s) (by positivity)
    (band_discrete hL hs hh) hn hd hr
  refine ⟨Matrix.of Y,fun i => s*w i,⟨?_,fun i => mul_pos hs (h.pos _),?_⟩,?_⟩
  · rw [vol_eq]
    exact Int.cast_ne_zero.mpr h.det
  · intro i
    rw [mul_row]
    exact h.small i
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← he]
  have hw := prod_nonneg (s:=univ) fun i _ => (h.pos i).le
  calc
    _ = (s^n * ∏ j, L j) * ∏ j, w j := by ring
    _ ≤ ((S.card:ℝ) * Fintype.card G) * ∏ j, w j := mul_le_mul_of_nonneg_right hv hw
    _ = ((S.card:ℝ) * ∏ j, w j) * Fintype.card G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)

end DG.Mesh
end FourTerm
