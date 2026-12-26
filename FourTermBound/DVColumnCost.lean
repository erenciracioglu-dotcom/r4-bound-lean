module

public import FourTermBound.DVColumnPack
public import FourTermBound.DVCubeFraction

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

def pool (j L : ℕ) := Fintype.piFinset (fun _ : Var j => band L)

lemma pool_pos (j L : ℕ) : (pool j L).Nonempty :=
  Fintype.piFinset_nonempty.mpr fun _ => band_pos _

lemma pool_size (j L : ℕ) : (pool j L).card = (2*L+1)^(j+1) := by
  simp [pool,Fintype.card_piFinset,band_size,Var]

lemma Spaced.freq_bound (h : Spaced H i m) (hm : 0 < m) (hL : 0 < L) :
    freq (pool j L) (fun x => tailVec x ∈ H) ≤ 1/(m:ℝ) + 1/(L:ℝ) := by
  rw [freq,pool,← avg.refresh _ (pool_pos j L) (some i)]
  apply avg.bound (pool_pos _ _)
  intro x _
  change freq (band L) (fun z => tailVec (Function.update x (some i) z) ∈ H) ≤ _
  rw [freq.eq,band_size]
  generalize he : ((band L).filter fun z => tailVec (Function.update x (some i) z) ∈ H).card = k
  have hh := h.line x L
  rw [he] at hh
  have ht : (k:ℝ)*m ≤ 2*L+m := by exact_mod_cast hh
  push_cast
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have h' : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht hp.le,hp,h',mul_pos hp h']

lemma one_cost (hm : 0 < m) (hL : 0 < L) (hu : m ≤ 6*L^3) :
    (1/(m:ℝ)+1/(L:ℝ))^3 * m ≤ 48 := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  have h' : 0 < (m:ℝ) := by linarith only [h]
  rcases le_total (m:ℝ) L with h₁|h₁
  · have he : 1/(m:ℝ)+1/(L:ℝ) ≤ 2/m := by rw [← one_add_one_eq_two,add_div]; linarith only [one_div_le_one_div_of_le h' h₁]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3) h'.le).trans
    field_simp
    nlinarith only [h]
  have he : 1/(m:ℝ)+1/(L:ℝ) ≤ 2/L := by rw [← one_add_one_eq_two,add_div]; linarith only [one_div_le_one_div_of_le hp h₁]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3) h'.le).trans
  field_simp
  linarith only [show (m:ℝ) ≤ 6*L^3 by exact_mod_cast hu]

end Count
end Cubes
end FourTerm
