module

public import FourTermBound.DVMeshFirst
public import FourTermBound.DVMeshMaps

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

theorem build (hL : ∀ i, 0 < L i) (hh : Short A L) (hc : Classes A φ)
    (he : (Fintype.card G:ℝ) = |vol A|) (hk : (n:ℝ) ≤ 2^k) :
    ∃ (Y : Table n) (ω : Vec n), Full A L Y ω k := by
  have hn : Nonempty G := ⟨φ 0⟩
  have ha : vol A ≠ 0 := abs_pos.mp (by rw [← he]; exact_mod_cast Fintype.card_pos)
  obtain ⟨Z,w,h,hp⟩ := first hL hh hc he
  obtain ⟨Y,ω,hf,hg,hw⟩ := h.saturate hL hk
  refine ⟨Y,ω,⟨hf,hh,hL,hg,ha,?_⟩⟩
  exact (mul_le_mul_of_nonneg_right ((hf.product_charge k).trans hw)
    (prod_nonneg fun i _ => (hL i).le)).trans (h.price_bound hL ha hp k)


end DG.Mesh
end FourTerm
