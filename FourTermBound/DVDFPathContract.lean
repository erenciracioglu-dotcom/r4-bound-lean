module

public import FourTermBound.DVDFPathShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Mixing
variable {G Y : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup Y] [Fintype Y] {m p q : ℕ}

lemma average_pair [NeZero q] (h : ∀ b : G, q • b = 0) (f g : G → ℝ) (hp : 0 < p)
    (m : ℕ) : avg univ (fun y : Family G m => along q f y * along p g y) =
      avg univ (fun y : Family G m => along q f y * g y.1) := by
  have hs : (univ : Finset (Fin m → Fin p)).Nonempty := ⟨fun _ => ⟨0,hp⟩,mem_univ _⟩
  simp_rw [show ∀ y : Family G m, along p g y =
    avg univ (fun t : Fin m → Fin p => g (evaluate G t y)) from fun _ => rfl,← avg.mul]
  rw [avg.commute]
  simp only [move_pair h,avg.const hs]

lemma short_dominates [NeZero q] (h : ∀ b : G, q • b = 0) (hp : 0 < p) (m : ℕ)
    (f : G → ℝ) :
    avg univ (fun y : Family G m => along q f y^2) ≤
      avg univ (fun y : Family G m => along p f y^2) := by
  have he := avg.mono (s:=univ) (fun (y : Family G m) _ =>
    show 2*(along q f y * along p f y) ≤ along q f y * along q f y + along p f y^2 from
      by nlinarith only [sq_nonneg (along q f y - along p f y)])
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [avg.mul,avg.add,average_pair h f f hp,average_pair h f f hq] at he
  simp_rw [show ∀ y : Family G m, along q f y^2 = along q f y * along q f y from
    fun _ => sq _]
  rw [average_pair h f f hq]
  linarith only [he]

/-- Full direction averaging on one prime-power block contracts squared
norms by p^(-m). The proof uses pairwise independence on a shorter cube. -/
theorem prime_bound (hp : Nat.Prime p) (h : ∀ b : G, (p^q) • b = 0) (m : ℕ)
    (f : G → ℝ) (hf : avg univ f = 0) :
    avg univ (fun y : Family G m => along (p^q) f y^2) ≤
      avg univ (fun x => f x^2) / (p:ℝ)^m := by
  have : NeZero (p^q) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact (short_dominates h hp.pos m f).trans_eq (short (prime_action hp h) hp.pos m f hf)

lemma block_cost (hp : Nat.Prime p) (h : ∀ b : G, (p^q) • b = 0) {B : ℝ}
    (hb : 100 ≤ B) (hbp : B ≤ p) (f : G → ℝ) (hf : avg univ f = 0) :
    avg univ (fun y : Family G 32 => along (p^q) f y^2) ≤
      ((B^16)⁻¹)^2 * avg univ (fun x => f x^2) := by
  apply (prime_bound hp h 32 f hf).trans
  rw [inv_pow,← pow_mul,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (avg.nonneg fun _ _ => sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by linarith only [hb]) hbp _)

end DF.Mixing
end FourTerm
