module

public import FourTermBound.DVDFTwoAxes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}

open DG
variable {S : Progressions J.n} {A : Axes J.n} {U₀ : Fin I.n → ℕ}


def Good (N : ℕ) (b : ℝ) (A : Axes m) (z : Pt m) :=
  primitive N (level (100*b)) (A.get z)

lemma wide_parameters (h : Settings I J N U₀ S b) (hb : 100 ≤ b) :
    exp (100*b) ≤ (N:ℝ) := by
  have hh : 100*b ≤ log N := by
    linarith only [h.short,mul_le_mul_of_nonneg_right hb (show 0 ≤ b by linarith only [hb]),
      pow_le_pow_right₀ (show 1 ≤ b by linarith only [hb]) (by decide : (2:ℕ) ≤ 23)]
  have hp : 0 < (N:ℝ) := by
    by_contra! hn
    have he := le_antisymm hn (Nat.cast_nonneg _)
    rw [he,log_zero] at hh
    linarith only [hb,hh]
  exact (le_log_iff_exp_le hp).mp hh

lemma rare (h : Settings I J N U₀ S b) (hb : 100 ≤ b) (A : Axes J.n)
    (y : Pt J.n) (hy : y ∈ S.support) :
    avg S.support (fun x => if ¬ Good N b A (y-x) then 1 else 0) ≤ exp (-(50*b)) := by
  let Z := projected S A
  let F (x : Pair) : ℝ := if ¬ primitive N (level (100*b)) (A.get y-x) then 1 else 0
  have he : avg S.support (fun x => if ¬ Good N b A (y-x) then 1 else 0) =
      avg Z F := by
    unfold Z
    rw [← projected_avg S A F]
    exact avg.congr fun x _ => by
      by_cases hx : primitive N (level (100*b)) (A.get (y-x))
      · have hh : primitive N (level (100*b)) (A.get y - A.get x) := hx
        simp only [F,Good,hx,hh,not_true_eq_false,ite_false]
      have hh : ¬ primitive N (level (100*b)) (A.get y - A.get x) := hx
      simp only [F,Good,ite_eq_left hh]
      exact ite_eq_left hx
  rw [he,avg]
  have hp : 0 < (Z.card:ℝ) := by exact_mod_cast card_pos.mpr (projected_pos S A)
  rw [div_le_iff₀ hp]
  unfold F
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show (50:ℝ)*b = 100*b/2 by ring]
  exact DG.proportion (by linarith only [hb]) (wide_parameters h hb)
    (projected_count h hb A) (projected_diff h A) _ (get_in A hy)

lemma good_axes {m : ℕ} (h : m = 32) : Nonempty (Axes m) := by
  subst m
  exact ⟨⟨0,1,by decide⟩⟩

end DF.Paths
end FourTerm
