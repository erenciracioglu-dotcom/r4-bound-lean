module

public import FourTermBound.DVMeshLarge
public import FourTermBound.DVMeshControl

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

lemma band_halves (A : Table n) (L : Vec n) (s : ℝ) : Halves (band A L s) := by
  intro p r h i
  have ht := h i
  rw [add_vecMul,asReal,Pi.add_apply,Int.cast_add,← two_mul,abs_mul,abs_of_pos (by norm_num :
    (0:ℝ) < 2)] at ht
  unfold asReal
  linarith only [ht]

lemma band_discrete (hL : ∀ i, 0 < L i) (hs : 0 < s) (hh : Short A L) :
    Discrete (band A L s) (8/s) := by
  intro p r h hp
  exact hh p (Scale.mono hp hL (by rw [mul_comm]; exact ((lt_div_iff₀ hs).mp h).le))

def rep (z : Bits n) : Pt n := fun i => (z i).val

lemma rep_bits (z : Bits n) : bits (rep z) = z := by
  ext i
  simp [bits,rep]

lemma room (A : Table n) (hL : ∀ i, 0 < L i) :
    ∃ s : ℝ, 0 < s ∧ ∀ z : Bits n, ∃ x, band A L s x 4 ∧ bits x = z := by
  let cost (z : Bits n) (i) := |asReal (vecMul (rep z) A) i| / L i
  have h0 (z i) : 0 ≤ cost z i := div_nonneg (abs_nonneg _) (hL i).le
  let R := ∑ z, ∑ i, cost z i
  have h1 : 0 ≤ R := sum_nonneg fun z _ => sum_nonneg fun i _ => h0 z i
  refine ⟨R+1,by linarith only [h1],fun z => ⟨rep z,fun i => ?_,rep_bits z⟩⟩
  have h2 : cost z i ≤ R :=
    (single_le_sum (f:=cost z) (fun i _ => h0 z i) (mem_univ i)).trans
      (single_le_sum (f:=fun z => ∑ i, cost z i)
        (fun z _ => sum_nonneg fun i _ => h0 z i) (mem_univ z))
  exact (div_le_iff₀ (hL i)).mp (show cost z i ≤ (R+1)*4 by linarith only [h1,h2])

end DG.Mesh
end FourTerm
