module

public import FourTermBound.AERegular

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {H ρ : ℝ}

lemma find_fine {factor : ℝ} (p : 0 < factor) (v : ℕ → ℝ) {n : ℕ} (h : 0 < n) (u : v n ≤ factor^n * v 0) :
    ∃ i < n, v (i+1) ≤ factor * v i := by
  by_contra! g
  have w (j : ℕ) (hj : j ≤ n) : factor^j * v 0 ≤ v j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) p.le).trans (g j hj).le
  obtain _|k := n
  · omega
  have z := mul_le_mul_of_nonneg_left (w k (by omega)) p.le
  rw [pow_succ',mul_assoc] at u
  exact (g k (by omega)).not_ge (u.trans z)


omit [Fintype G] in
lemma fine_growth (Γ : Finset (CharG G)) (h : 0 < ρ) :
    100^Γ.card ≤ (1+ρ)^(⌈100/ρ⌉₊*(Γ.card+1)) := by
  have hh : 100 ≤ (1+ρ)^⌈100/ρ⌉₊ := by
    apply le_trans _ (one_add_mul_le_pow (by linarith only [h]) _)
    linarith only [(div_le_iff₀ h).mp (Nat.le_ceil (100/ρ))]
  rw [pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 100) (Nat.le_succ Γ.card)).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

structure Fine (Γ : Finset (CharG G)) (r H ρ : ℝ) : Prop where
  pos : 0 < r
  cap : r ≤ 1
  reg : size (ball Γ (r+r/H)) ≤ (1+ρ)*size (ball Γ (r-r/H))

theorem fine (Γ : Finset (CharG G)) {r : ℝ} (hr : 0 < r) (hc : r ≤ 1)
    (hp' : 0 < ρ) (_hH : 0 < H) (h : 4*(100/ρ+1)*(size Γ+1) ≤ H) :
    ∃ u : ℝ, r/2 ≤ u ∧ u ≤ r ∧ Fine Γ u H ρ := by
  let n := ⌈100/ρ⌉₊*(Γ.card+1)
  let w := (1/(4*(n:ℝ)))*r
  let q := fun i : ℕ => r/2+(i:ℝ)*(2*w)
  let v := fun i : ℕ => size (ball Γ (q i))
  have hn : 0 < ⌈100/ρ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hp : 0 < n := by unfold n; positivity
  have wp : 0 < w := by unfold w; positivity
  have en : 4*(n:ℝ) ≤ H := by
    apply le_trans _ h
    rw [mul_assoc]
    unfold n size
    push_cast
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity))
      (by norm_num)
  have e : q n = r := by
    dsimp [q,w]
    field_simp
    ring
  have b : v n ≤ (1+ρ)^n * v 0 := by
    dsimp [v]
    rw [e,show q 0 = r/2 by simp [q]]
    have a := ball_double Γ (show 0 < r/2 by positivity)
    rw [show 2*(r/2)=r by ring] at a
    exact a.trans (mul_le_mul_of_nonneg_right (fine_growth Γ hp') (size_nonneg _))
  obtain ⟨i,hi,u⟩ := find_fine (by positivity) v hp b
  have inc : q (i+1) = q i+2*w := by dsimp [q]; push_cast; ring
  have l : r/2 ≤ q i := le_add_of_nonneg_right (by positivity)
  have d : q (i+1) ≤ r := by
    apply le_trans _ e.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hi) (by positivity))
  let z := q i+w
  have z0 : r/2 ≤ z := by unfold z; linarith
  have z1 : z ≤ r := by unfold z; linarith
  have a : z/H ≤ w := by
    rw [div_eq_inv_mul,← one_div]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity) en) z1 (by linarith) (by positivity)
  refine ⟨z,z0,z1,by linarith,z1.trans hc,?_⟩
  have j : z+z/H ≤ q (i+1) := by dsimp [z] at *; linarith
  have k : q i ≤ z-z/H := by dsimp [z] at *; linarith
  exact (size_mono (ball_mono Γ j)).trans (u.trans (mul_le_mul_of_nonneg_left
    (size_mono (ball_mono Γ k)) (by positivity)))


end CZ
end FourTerm
