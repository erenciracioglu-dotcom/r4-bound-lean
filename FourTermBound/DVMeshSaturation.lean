module

public import FourTermBound.DVMeshReplace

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

lemma descent (h : vol Y ≠ 0) (he : place Y z = asReal q)
    (hz : Bounded z (1/2)) (i : Fin n) :
    (Y.updateRow i q).det.natAbs < Y.det.natAbs := by
  have ht : |vol (Y.updateRow i q)| < |vol Y| := by
    rw [vol_replace he,abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr h) ((hz i).trans_lt (by norm_num))
  rw [vol_eq,vol_eq] at ht
  apply (Nat.cast_lt (α:=ℤ)).mp
  rw [Int.natCast_natAbs,Int.natCast_natAbs]
  exact_mod_cast ht

theorem Family.saturate (h : Family A L Y ω) (hL : ∀ j, 0 < L j)
    (hk : (n:ℝ) ≤ 2^k) : ∃ (Z : Table n) (w : Vec n),
      Family A L Z w ∧ Generates Z ∧ charge Z w k ≤ charge Y ω k := by
  generalize hm : Y.det.natAbs = m
  induction m using Nat.strong_induction_on generalizing Y ω with
  | ind m ih =>
    by_cases hn : Generates Y
    · exact ⟨Y,ω,h,hn,le_rfl⟩
    obtain ⟨q,z,he,hz,i,hi,ht⟩ := centered (ω:=ω) h.nz hn
    obtain ⟨Z,w,hf,hg,hc⟩ := ih _ ((descent h.nz he hz i).trans_eq hm)
      (h.replace hL he hz hi ht) rfl
    exact ⟨Z,w,hf,hg,hc.trans (charge_replace h he hz i hk)⟩

lemma Family.product_charge (h : Family A L Y ω) (k : ℕ) :
    (∏ j, ω j) ≤ charge Y ω k :=
  le_mul_of_one_le_left (prod_nonneg fun j _ => (h.pos j).le)
    (one_le_pow₀ (vol_pos h.nz))


end DG.Mesh
end FourTerm
