module

public import FourTermBound.DVDDAnnihilator

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

namespace Completed
variable (h : Completed J X W ω S K L)
include h

theorem generators (hc : (L+L)+(L+L)+1 ≤ B) :
    VerticalGenerators (plane W S) B := by
  obtain ⟨a,ha,hb,he⟩ := h.vertical_denom
  choose z hz using he
  let U := Submodule.span ℝ {y | vertical J.n y ∈ plane W S ∧
    Bounded y (exp B) ∧ ∃ p, y = asReal p}
  let T : Vec d →ₗ[ℝ] Vec d :=
    LinearMap.id - (discard W S).comp (LinearMap.inr ℝ (Vec J.n) (Vec d))
  have ht (y) : T y = y-discard W S (vertical J.n y) := rfl
  have hx : (a:ℝ) ≠ 0 := by positivity
  have hab : 1 ≤ exp (L+L) := one_le_exp (add_nonneg h.nn h.nn)
  have hgen (i : Fin d) : T (asReal (axis i)) ∈ U := by
    apply (Submodule.smul_mem_iff U hx).mp
    apply Submodule.subset_span
    refine ⟨?_,?_,?_⟩
    · have hm := project_mem h.family.nonzero (unit J.n i) (fun _ hi => h.vertical_rows hi)
      have hu := (plane W S).smul_mem (a:ℝ) hm
      change (a:ℝ) • vertical J.n (T (asReal (axis i))) ∈ plane W S at hu
      simpa only [vertical,Prod.smul_mk,smul_zero] using hu
    · intro j
      rw [ht,Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast,Pi.sub_apply]
      have hv : |asReal (axis i) j| ≤ 1 := by
        rw [axis_real,Pi.single_apply]
        split <;> norm_num
      apply (mul_le_mul hb ((abs_sub _ _).trans (add_le_add hv (h.vertical_size i j)))
        (abs_nonneg _) (exp_pos _).le).trans
      apply le_trans _ (exp_monotone hc)
      rw [exp_add _ 1,exp_add (L+L)]
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 1)
        (show 0 ≤ exp (L+L)*exp (L+L) by positivity),
        mul_le_mul_of_nonneg_left hab (exp_pos (L+L)).le]
    refine ⟨fun j => (a:ℤ)*axis i j-z i j,?_⟩
    rw [ht,smul_sub]
    change (a:ℝ) • asReal (axis i) - (a:ℝ) • discard W S (unit J.n i) = _
    rw [hz]
    ext j
    simp [asReal]
  intro y hy
  have hh : T y = y := by rw [ht,discard_zero hy,sub_zero]
  have hs : y = ∑ j, y j • asReal (axis j) := by
    ext i
    simp [axis_real,Pi.single_apply]
  change y ∈ U
  rw [← hh]
  rw [hs,map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact U.smul_mem _ (hgen i)

end Completed

end Volume

end DD
end FourTerm
