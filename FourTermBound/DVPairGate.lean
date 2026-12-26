module

public import FourTermBound.DVProductBasis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}

variable {α β : Type} {s t' : Finset α}

def gate (s : Finset α) (g : α → ℂ) (x : α) := if x ∈ s then g x else 0

lemma gate_cap {f : α → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (s : Finset α) (x : α) :
    ‖gate s f x‖ ≤ 1 := by
  unfold gate
  split
  · exact hf _
  simp

lemma gated (hs : s.Nonempty) (hi : s ⊆ t') (g f : α → ℂ) :
    cavg s (fun x => g x * f x) =
      ((t'.card:ℂ)/(s.card:ℂ)) * cavg t' (fun x => gate s g x * f x) := by
  have he : ∑ x ∈ t', gate s g x * f x = ∑ x ∈ s, g x * f x := by
    have ht : t'.filter (fun x => x ∈ s) = s := by
      ext x
      rw [mem_filter,and_iff_right_iff_imp]
      exact fun hx => hi hx
    simp only [gate,ite_mul,zero_mul,← sum_filter,ht]
  have hp : (t'.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr (hs.mono hi)).ne'
  have hp' : (s.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [cavg,cavg,he,Complex.ofReal_natCast,Complex.ofReal_natCast]
  field_simp

lemma reweight (he : (t'.card:ℝ) ≤ exp a*s.card) :
    ‖(t'.card:ℂ)/(s.card:ℂ)‖ ≤ exp a := by
  rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (exp_pos _).le he

lemma c_refresh {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset α)
    (hs : (Fintype.piFinset S).Nonempty) (i : ι) (f : (ι → α) → ℂ) :
    cavg (Fintype.piFinset S) f = cavg (Fintype.piFinset S)
      (fun x => cavg (S i) fun z => f (Function.update x i z)) := by
  apply Complex.ext
  · simp only [cavg.re]
    exact (avg.refresh S hs i (fun x => (f x).re)).symm
  simp only [cavg,Complex.div_ofReal_im,Complex.im_sum]
  exact (avg.refresh S hs i (fun x => (f x).im)).symm

lemma large_entry {g : α → ℂ} (hs : s.Nonempty) (hb : b ≤ ‖cavg s g‖) :
    ∃ x ∈ s, b ≤ ‖g x‖ := by
  obtain ⟨x,hx,he⟩ := exists_max_image s (fun x => ‖g x‖) hs
  exact ⟨x,hx,hb.trans (cavg.norm_le hs he)⟩

lemma many_directions (i k : Var j) (f : Col j → Col j → ℂ)
    (h : b ≤ ‖cavg (pool j L) (fun x => cavg (pool j L) (f x))‖) :
    ∃ x y : Col j, b ≤ ‖cavg (band L) (fun u =>
      cavg (band L) fun v => f (Function.update x i u) (Function.update y k v))‖ := by
  rw [pool,c_refresh _ (pool_pos j L) i] at h
  obtain ⟨x,_,hx⟩ := large_entry (pool_pos _ _) h
  rw [cavg.comm,c_refresh _ (pool_pos j L) k] at hx
  obtain ⟨y,_,hy⟩ := large_entry (pool_pos _ _) hx
  rw [cavg.comm] at hy
  exact ⟨x,y,hy⟩

end Series
end Cubes
end FourTerm
