module

public import FourTermBound.DVSelectRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

open DK Matrix
namespace Selection
variable {R : Finset (Pt m)} {S : Frame m}

lemma small_det {M : Rows m} (hm : (m:ℝ) ≤ B) (hg : ∀ i, smallRow (M i) (exp B)) :
    |(M.det:ℝ)| ≤ exp (2*m*B) := by
  apply (bounded_det hg).trans
  have hf : (m.factorial:ℝ) ≤ (exp B)^m :=
    (show (m.factorial:ℝ) ≤ (m:ℝ)^m by exact_mod_cast Nat.factorial_le_pow _).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hm,add_one_le_exp B]) m)
  apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (congrArg exp (by ring))

lemma small_adj (hm : (m:ℝ) ≤ B) (hg : S.good B) (i j : Fin m) :
    |(S.M.adjugate i j:ℝ)| ≤ exp (2*m*B) := by
  rw [adjugate_apply]
  apply small_det hm
  intro l t
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · simpa only [Int.cast_one,abs_one] using one_le_exp ((Nat.cast_nonneg _).trans hm)
    · simpa only [Int.cast_zero,abs_zero] using (exp_pos B).le
  exact hg l t

lemma det_large (S : Frame m) : 1 ≤ |(S.M.det:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |S.M.det| by
    have he := abs_pos.mpr S.det
    omega)

lemma significant (T : Inserted F H s r m) (a : β → ℝ) (θ : β → Vec m) :
    ∃ S : Frame m, Basis (important T.cost s a T.test θ) S ∧ S.good (11*T.cost) := by
  obtain ⟨S,hS⟩ := select (important T.cost s a T.test θ)
  exact ⟨S,hS,hS.uses.height (by linarith only [T.large])
    (fun _ hu => band_height T.large (mem_filter.mp hu).1)⟩

lemma vertical (D : DJ.Expansion F (b^2))
    (s : Finset β) (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k) :
    ∃ S : Frame k, Basis (active D s a X Z (cutoff b)) S ∧ S.good (b^10) := by
  obtain ⟨S,hS⟩ := select (active D s a X Z (cutoff b))
  refine ⟨S,hS,hS.uses.height (by positivity) (fun u hu => ?_)⟩
  have hu' : u ∈ D.rows := (mem_filter.mp hu).1
  rw [show (10:ℕ) = 2*5 by rfl,pow_mul]
  exact (D.modes u hu').small

end Selection

end Signal
end FourTerm
