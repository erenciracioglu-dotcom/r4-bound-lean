module

public import FourTermBound.DVGeometric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fourier
open Grid
variable {α β : Type}

def hit [DecidableEq β] (x y : β) : ℝ := if x = y then 1 else 0

lemma collision [DecidableEq β] {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (F : α → β) (hf : ∀ i ∈ s, F i ∈ t) :
    1 / (t.card:ℝ) ≤ avg s (fun i => avg s (fun j => hit (F i) (F j))) := by
  let p (b : β) := avg s (fun i => hit (F i) b)
  have hp : ∑ b ∈ t, p b = 1 := by
    unfold p
    rw [avg.commute_sum,← avg.const hs 1]
    apply avg.congr
    intro i hi
    simp [hit,hf i hi]
  have hp' (b : β) : p b ^ 2 =
      avg s (fun i => avg s (fun j => hit (F i) b * hit (F j) b)) := by
    simp only [avg.mul s (fun j => hit (F j) b),avg.mul_right,p,sq]
  have h₂ : (∑ b ∈ t, p b ^ 2) = avg s (fun i => avg s (fun j => hit (F i) (F j))) := by
    simp_rw [hp']
    rw [avg.commute_sum]
    refine avg.congr fun i _ => ?_
    rw [avg.commute_sum]
    refine avg.congr fun j hj => ?_
    simp [hit,hf j hj,eq_comm]
  have hh := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) p
  simp only [one_mul,hp,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr ht : (0:ℝ) < t.card),mul_comm,← h₂]
  exact hh

def copies (s : Finset α) (d : ℕ) := Fintype.piFinset fun _ : Fin d => s

lemma copies_mem {s : Finset α} {d : ℕ} {x : Fin d → α} :
    x ∈ copies s d ↔ ∀ i, x i ∈ s := Fintype.mem_piFinset

lemma copies_pos {s : Finset α} (hs : s.Nonempty) (d : ℕ) : (copies s d).Nonempty := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨fun _ => a,copies_mem.mpr (fun _ => ha)⟩

lemma copy_power (s : Finset α) (d : ℕ) (f : α → ℂ) :
    cavg (copies s d) (fun x => ∏ i, f (x i)) = cavg s f ^ d := by
  rw [cavg,cavg,div_pow,copies,Fintype.card_piFinset]
  have he := prod_univ_sum (fun _ : Fin d => s) (fun _ i => f i)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [← he,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,Complex.ofReal_pow]

end Fourier
end FourTerm
