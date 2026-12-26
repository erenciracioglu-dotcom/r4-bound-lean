module

public import FourTermBound.DVDGBlockLaw
public import FourTermBound.DVDGWindow
public import FourTermBound.DVDISlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

namespace Axes
variable (A B : Axes J.n) {V : Progressions J.n}

lemma one_axis (hr : Ranges I J N U b) (hv : DI.Slice R J V) (j : Fin J.n) {x y : ℤ}
    (hx : x ∈ Ico 0 (V.len j:ℤ)) (hy : y ∈ Ico 0 (V.len j:ℤ)) :
    V.step*(x-y).natAbs ≤ N := by
  have h (t : ℤ) (ht : t ∈ Ico 0 (V.len j:ℤ)) :
      0 ≤ V.base j + V.step*t ∧ V.base j + V.step*t < N := by
    have hh := mem_Ico.mp (hv.at_axis j (mem_image.mpr ⟨t,ht,rfl⟩))
    exact ⟨hh.1,hh.2.trans_le (by exact_mod_cast hr.sides j)⟩
  have he : (V.step:ℤ) * |x-y| ≤ N := by
    rw [← abs_of_nonneg (Int.natCast_nonneg V.step),← abs_mul,abs_le]
    constructor <;> linarith only [h _ hx,h _ hy]
  rw [← Int.natCast_natAbs,← Nat.cast_mul] at he
  exact_mod_cast he

lemma safe_window (hr : Ranges I J N U b) (hv : DI.Slice R J V)
    (z : Pair) (hz : z ∈ A.window V) (w : Pair) (hw : w ∈ A.window V) :
    safe N V.step (z-w) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  obtain ⟨h₃,h₄⟩ := mem_product.mp hw
  exact ⟨one_axis hr hv A.i h₁ h₃,one_axis hr hv A.j h₂ h₄⟩

lemma large_window (hr : Ranges I J N U b) (hv : DI.Slice (b^9300) J V)
    (hh : 100*b^9300 ≤ R) :
    (N:ℝ)^2 ≤ exp (R/4)*(A.window V).card := by
  have hb := hr.large
  have hp : 1 ≤ b^9300 := one_le_pow₀ (by linarith only [hb])
  have hl (j : Fin J.n) : (N:ℝ) ≤ exp (R/8)*V.len j := by
    have ht : 2 ≤ exp (R/8)*exp (-(b^9300)) := by
      rw [← exp_add]
      linarith only [hh,hp,add_one_le_exp (R/8 + -(b^9300))]
    apply (Nat.cast_le.mpr (hr.half j)).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hv.length j) (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (J.H j))]
  rw [sq,A.window_size,Nat.cast_mul]
  apply (mul_le_mul (hl A.i) (hl A.j) (Nat.cast_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add,show R/8+R/8=R/4 by ring]

theorem spread_window (hr : Ranges I J N U b) (hv : DI.Slice (b^9300) J V)
    (hh : 100*b^9300 ≤ R) (hn : R ≤ log N) :
    Spread (A.window V) (columns U) (shift I V.step) (exp (-(R/2))) (exp (10*b*R)) := by
  have he : b ≤ b^9300 := le_self_pow₀ (by linarith only [hr.large]) (by decide)
  exact spread hr V.positive (by linarith only [hr.large,he,hh]) hn
    (A.window_pos V) (A.large_window hr hv hh) (A.safe_window hr hv)

end Axes

end DG
end FourTerm
