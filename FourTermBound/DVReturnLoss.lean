module

public import FourTermBound.DVCorner

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {I J : Box} {B r u : ℝ} {g : ℕ}

lemma Cut.avg_lb (j : Cut J I) (hv : I.volume-r ≤ J.volume)
    {f : Pt I.n → ℝ} {s : Pt J.n → ℝ} (hf : ∀ x ∈ I.sites, 0 ≤ f x)
    (hs : ∀ x ∈ J.sites, s x ≤ f (j.atPt x)) (hu : 0 ≤ u) (h : u ≤ avg J.sites s) :
    u * exp (-r) ≤ avg I.sites f := by
  have he : (I.sites.card:ℝ) * exp (-r) ≤ J.sites.card := by
    have hi := exp_monotone hv
    rw [Box.volume,Box.volume,sub_eq_add_neg,exp_add,exp_log I.real_card,exp_log J.real_card] at hi
    exact hi
  rw [avg,le_div_iff₀ I.real_card,mul_assoc,mul_comm (exp _)]
  rw [avg,le_div_iff₀ J.real_card] at h
  apply (mul_le_mul_of_nonneg_left he hu).trans
  apply h.trans
  apply le_trans (sum_le_sum hs)
  rw [← sum_image (show Set.InjOn j.atPt J.sites from j.inj)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr j.into) (fun x hx _ => hf x hx)

namespace Corner

def fraction (B : ℝ) := exp (-(B^8))

lemma small (hb : 100 ≤ B) : fraction B ≤ 1/3 := by
  rw [fraction,exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  linarith only [add_one_le_exp (B^8),hb,
    le_self_pow₀ (by linarith only [hb] : 1 ≤ B) (by decide : (8:ℕ) ≠ 0)]

lemma log_size (I : Box) (hg : 0 < g) (hl : (g:ℝ) ≤ exp (B^8)) (i : Fin I.n) :
    log (I.H i) - 2*B^8 ≤ log ((box I g (fraction B)).H i) := by
  have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have he : 0 < fraction B := exp_pos _
  have ht : fraction B * I.H i / g ≤ ((box I g (fraction B)).H i:ℝ) := by
    change _ ≤ (↑(⌊fraction B * I.H i / g⌋₊ + 1):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hh := log_le_log (by positivity) ht
  rw [log_div (by positivity) (by positivity),log_mul he.ne' hi.ne',fraction,log_exp] at hh
  unfold fraction
  linarith only [hh,(log_le_iff_le_exp (by positivity)).mpr hl]

lemma volume (hn : (I.n:ℝ) ≤ B) (hg : 0 < g) (hl : (g:ℝ) ≤ exp (B^8)) :
    I.volume - 2*B^9 ≤ (box I g (fraction B)).volume := by
  have h := sum_le_sum (s:=univ) (fun i _ => log_size I hg hl i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Box.volume_sum,Box.volume_sum]
  linarith only [h,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ B^8)]

end Corner
end FourTerm
