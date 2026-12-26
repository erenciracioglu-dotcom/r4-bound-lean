module

public import FourTermBound.DVColumnCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}

abbrev Table (n j : ℕ) := Fin n → Col j

def mats (n j L : ℕ) := Fintype.piFinset (fun _ : Fin n => pool j L)

def rows (X : Table n j) : Data n j := fun i t => X t i

def imageGroup (X : Table n j) := (differences (rows X)).range

lemma contains (X : Table n j) (t : Fin n) : tailVec (X t) ∈ imageGroup X := by
  apply AddMonoidHom.mem_range.mpr
  refine ⟨unitAt t,?_⟩
  funext i
  exact Cube.unit t (rows X (some i))

lemma det_size {X : Table n j} (hj : j ≤ 3) (hL : 0 < L) (hx : X ∈ mats n j L)
    (p : Fin j → Fin n) : (Cube.pivot (rows X) p).det.natAbs ≤ 6*L^3 := by
  have he (i : Fin j) : smallRow (Cube.pivot (rows X) p i) (L:ℝ) := by
    intro t
    have hh := mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx (p t)) (some i))
    change |(X (p t) (some i):ℝ)| ≤ _
    exact abs_le.mpr (by exact_mod_cast hh)
  have hf : (j.factorial:ℝ) ≤ 6 := by
    exact_mod_cast (Nat.factorial_le hj).trans (by decide : Nat.factorial 3 ≤ 6)
  have hu := (DK.bounded_det he).trans (mul_le_mul hf
    (pow_le_pow_right₀ (by exact_mod_cast hL : (1:ℝ) ≤ L) hj) (by positivity) (by norm_num))
  have hc : |(Cube.pivot (rows X) p).det| ≤ (6:ℤ)*L^3 := by exact_mod_cast hu
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] using hc)

lemma Spaced.columns (h : Spaced H i m) (hm : 0 < m) (hL : 0 < L) (hu : m ≤ 6*L^3) :
    freq (mats 32 j L) (fun X => ∀ t, tailVec (X t) ∈ H) ≤ 48^10/(m:ℝ)^10 := by
  rw [mats,freq.pi _ (fun _ x => tailVec x ∈ H),prod_const,card_univ,Fintype.card_fin]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  have ha := h.freq_bound hm hL
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (freq.nn _ _) ha 3) hp.le).trans
    (one_cost hm hL hu)
  have he := pow_le_pow_left₀ (by exact mul_nonneg (pow_nonneg (freq.nn _ _) _) hp.le) hh 10
  rw [mul_pow,← pow_mul] at he
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (freq.nn _ _) (freq.le _ _) (by decide : (3:ℕ)*10 ≤ 32))
    (by positivity)).trans he

def represented (c : Code j m) (X : Table 32 j) :=
  Presents (imageGroup X) c ∧ ∃ i, Spaced (imageGroup X) i m

theorem represented_bound (c : Code j m) (hm : 0 < m) (hL : 0 < L) (hu : m ≤ 6*L^3) :
    freq (mats 32 j L) (represented c) ≤ 48^10/(m:ℝ)^10 := by
  by_cases he : ∃ X, represented c X
  · obtain ⟨X,hx,i,hi⟩ := he
    refine (freq.mono ?_).trans (hi.columns hm hL hu)
    intro Y _ hy t
    rw [hx.unique hy.1]
    exact contains Y t
  push Not at he
  simp [freq,avg,he]
  positivity

end Count
end Cubes
end FourTerm
