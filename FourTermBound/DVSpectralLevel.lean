module

public import FourTermBound.DVSeriesTail
public import FourTermBound.DVSeriesCount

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
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}
variable {c : (Pos j → ℤ) → ℂ}

structure Spectrum (j l M : ℕ) (S a : ℝ) (c : (Pos j → ℤ) → ℂ) : Prop where
  order : j ≤ 3
  size : 40000 ≤ l
  low : 100 ≤ a
  scale : 1 ≤ S
  period : 0 < M
  cost : (M:ℝ) ≤ exp (3*a^3)*S
  unit : ∀ x ∈ mesh j M, ‖c x‖ ≤ 1
  curve : ∀ h : ℝ, 0 ≤ h → ∀ x ∈ mesh j M, exp (-h) ≤ ‖c x‖ →
    ∀ i, Approx S (exp (300*(a+h/l))) (point M x i)

namespace Spectrum

variable (p : Spectrum j l M S a c)
include p

lemma saving (hh : 0 ≤ h) : 10000*(h/(l:ℝ)) ≤ h/4 := by
  have hl : (40000:ℝ) ≤ l := by exact_mod_cast p.size
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < (l:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_left hl hh]

lemma levels : SparseLevels (mesh j M) (fun x => ‖c x‖) (10000*a^3) := by
  intro h hh
  have he : (mesh j M).filter (fun x => exp (-h) ≤ ‖c x‖) ⊆
      good j M S (exp (300*(a+h/l))) := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact good_mem.mpr ⟨hx,p.curve h hh x hx ht⟩
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  apply (good_card p.order p.low (by positivity) p.scale p.period p.cost).trans
  exact exp_monotone (add_le_add le_rfl (p.saving hh))

omit p in
lemma absorb {x y : ℝ} (h : x+2 ≤ y) : 3*exp x ≤ exp y := by
  apply (mul_le_mul_of_nonneg_right
    (show 3 ≤ exp 2 by linarith only [add_one_le_exp 2]) (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_monotone (by linarith)

lemma mass : ∑ x ∈ mesh j M, ‖c x‖ ≤ exp (10001*a^3) := by
  apply (p.levels.mass (Subset.refl _) (le_refl 0)
    (by simpa only [neg_zero,exp_zero] using p.unit) (fun _ _ => norm_nonneg _)).trans
  have ha := p.low
  have ha' : a ≤ a^3 := le_self_pow₀ (by linarith) (by decide)
  exact absorb (by linarith)

def kept (M : ℕ) (c : (Pos j → ℤ) → ℂ) (R : ℝ) :=
  (mesh j M).filter fun x => exp (-(400*R)) ≤ ‖c x‖

lemma cutoff (hr : a^4 ≤ R) : 100*a^3 ≤ R := by
  apply le_trans _ hr
  rw [show a^4 = a*a^3 by ring]
  exact mul_le_mul_of_nonneg_right p.low (by have := p.low; positivity)

lemma tail (hr : a^4 ≤ R) :
    ∑ x ∈ (mesh j M) \ kept M c R, ‖c x‖ ≤ exp (-R) := by
  have ha := p.low
  have hr' := p.cutoff hr
  have ha' : a ≤ a^3 := le_self_pow₀ (by linarith) (by decide)
  apply (p.levels.mass sdiff_subset (by linarith : 0 ≤ 400*R) ?_
    (fun _ _ => norm_nonneg _)).trans
  · exact absorb (by linarith)
  intro x hx
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
  exact le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hm,he⟩))

lemma kept_card (hr : a^4 ≤ R) :
    ((kept M c R).card:ℝ) ≤ exp (200*R) := by
  have hp : 0 ≤ R := (by positivity : 0 ≤ a^4).trans hr
  apply (p.levels (400*R) (by positivity)).trans
  exact exp_monotone (by linarith only [p.cutoff hr])

lemma kept_approx (hr : a^4 ≤ R) {x : Pos j → ℤ} (hx : x ∈ kept M c R) (i : Pos j) :
    Approx S (exp (600*R)) (point M x i) := by
  have hp : 0 ≤ R := (by positivity : 0 ≤ a^4).trans hr
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  apply (p.curve (400*R) (by positivity) x hm he i).mono
  have h := p.saving (show 0 ≤ 400*R by positivity)
  have ha := le_self_pow₀ (show 1 ≤ a by linarith only [p.low]) (by decide : (4:ℕ) ≠ 0)
  exact exp_monotone (by linarith only [ha,hr,h,hp])

end Spectrum
end Series
end Cubes
end FourTerm
