module

public import FourTermBound.DVGridWeight

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Grid

theorem resolution {h : ℝ} {k : ℕ} (hp : 0 < h) (hh : h ≤ 1/4) (hk : 0 < k) :
    ∃ M : ℕ, 2*(k+1) ≤ M ∧ h/4 ≤ (k:ℝ)/M ∧ (k:ℝ)/M ≤ h ∧ (↑(k+1:ℕ):ℝ)/M ≤ h := by
  let M := ⌈(2*k:ℝ)/h⌉₊
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 2*k ≤ (M:ℝ)*h := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hc' : (M:ℝ)*h ≤ 4*k := by
    have t : (M:ℝ) < (2*k:ℝ)/h+1 := Nat.ceil_lt_add_one (by positivity)
    have v : ((M:ℝ)-1)*h < 2*k := (lt_div_iff₀ hp).mp (by linarith only [t])
    linarith only [hh,hk',v]
  have hM : 2*(k+1) ≤ M := by
    have t : (2:ℝ)*(k+1) ≤ M := by
      linarith only [hc,hk',mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)]
    exact_mod_cast t
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨M,hM,(le_div_iff₀ hm).mpr ?_,(div_le_iff₀ hm).mpr ?_,(div_le_iff₀ hm).mpr ?_⟩
  · linarith only [hc']
  · linarith only [hc,hk']
  · rw [Nat.cast_succ]
    linarith only [hc,hk']

end Grid
end FourTerm
