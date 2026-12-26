module

public import FourTermBound.DVStride
public import FourTermBound.DVFreeze

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Stride

variable {I : Box} {g : ℕ}
open Smoothing

lemma lengths (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) (i : Fin I.n) :
    I.H i ≤ 2*g*(box I g t).H i ∧ g*(box I g t).H i ≤ 2*I.H i := by
  have h : 0 < (g:ℤ) := by omega
  exact len_bounds (Int.emod_nonneg (t i) h.ne') (Int.emod_lt_of_pos _ h) (hh i)

lemma loss (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) :
    I.volume - I.n*log (2*(g:ℝ)) ≤ (box I g t).volume := by
  rw [Box.volume_sum,Box.volume_sum,sub_le_iff_le_add]
  have h₁ (i : Fin I.n) :
      log (I.H i) ≤ log ((box I g t).H i) + log (2*(g:ℝ)) := by
    have he := (lengths t hg hh i).1
    have he' : (I.H i:ℝ) ≤ 2*g*((box I g t).H i:ℝ) := by exact_mod_cast he
    have h₀ : 0 < ((box I g t).H i:ℝ) := by exact_mod_cast (box I g t).pos i
    have hs := log_le_log (by exact_mod_cast I.pos i) he'
    rwa [log_mul (by positivity) h₀.ne',add_comm] at hs
  have h := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  exact h

lemma displacement (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i)
    {x y : Pt (box I g t).n} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, |(x i:ℝ)-y i| ≤ ε*(box I g t).H i) (i : Fin I.n) :
    |((cut t hg hh).atPt x i:ℝ) - (cut t hg hh).atPt y i| ≤ (2*ε)*I.H i := by
  change |(↑(rems g t i + (g:ℤ)*x i):ℝ) - (↑(rems g t i + (g:ℤ)*y i):ℝ)| ≤ _
  rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg g)]
  apply le_trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg g))
  rw [mul_left_comm,mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (lengths t hg hh i).2) hε

lemma preserve (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i)
    {f : Pt I.n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ I.sites, ¬Matches g x t → f x ≤ 0) (ha : c < avg I.sites f) :
    c < avg (box I g t).sites (f ∘ (cut t hg hh).atPt) := by
  let j := cut t hg hh
  let S := (box I g t).sites.image j.atPt
  have h₁ : S ⊆ I.sites := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact j.into _ hy
  have h₂ : (∑ x ∈ I.sites \ S, (f x-c)) ≤ 0 := by
    apply sum_nonpos
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact sub_nonpos.mpr ((hf x hx (fun h => hn (mem_image.mpr (covers hg hh hx h)))).trans hc)
  have he := sum_sdiff (f:=fun x => f x-c) h₁
  rw [Box.better] at ha ⊢
  have h : 0 < ∑ x ∈ S, (f x-c) := by linarith only [ha,h₂,he]
  unfold S at h
  rw [sum_image (show Set.InjOn j.atPt ((box I g t).sites : Set _) from j.inj)] at h
  exact h

end Stride
end FourTerm
