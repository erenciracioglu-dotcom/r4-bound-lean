module

public import FourTermBound.DVDGCube
public import FourTermBound.DVDGRectCap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G] {C : Pairing G} {f : G → ℂ}
  {α β : Type} {s q p : Finset α} {t : Finset β} {v : β → α → G}
  {δ μ θ L M N ε η ρ : ℝ}

/-- A short sum of products in the two independent pairs of coordinates. -/
def Separable (a : α → α → ℂ) (L δ : ℝ) :=
  ∃ (ι : Type) (T : Finset ι) (u w : ι → α → ℂ), (T.card:ℝ) ≤ L ∧
    (∀ i ∈ T, ∀ z, ‖u i z‖ ≤ 1) ∧ (∀ i ∈ T, ∀ z, ‖w i z‖ ≤ 1) ∧
    ∀ z y, ‖a z y - ∑ i ∈ T, u i z * w i y‖ ≤ δ

lemma of_second {x : ℝ} (he : x^2 ≤ L) (h : 0 < η) : x ≤ η + η⁻¹*L := by
  rw [← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ h]
  nlinarith only [he,sq_nonneg (x-η),sq_nonneg x]

omit [Fintype G] in
lemma Separable.bound {a : α → α → ℂ} (h : Separable a L δ)
    (hs : s.Nonempty) (hq : q.Nonempty) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u w : α → G) (x : G) (hη : 0 < η) :
    ‖cavg s (fun z => cavg q fun y => f (x+u z+w y) * a z y)‖ ≤
      δ + L*(η + η⁻¹*rectangle s q u w f x) := by
  obtain ⟨ι,T,b,c,ht,hb,hc,he⟩ := h
  let g (z y : α) := ∑ i ∈ T, b i z * c i y
  let H (a : α → α → ℂ) := cavg s fun z => cavg q fun y => f (x+u z+w y) * a z y
  have ha : ‖H a-H g‖ ≤ δ := by
    apply cavg.dist hs
    intro z _
    apply cavg.dist hq
    intro y _
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (he z y)
  apply (norm_le_norm_sub_add (H a) (H g)).trans
  refine add_le_add ha ?_
  have hx : H g = ∑ i ∈ T, cavg s (fun z => b i z * cavg q
      fun y => f (x+u z+w y) * c i y) := by
    simp only [H,g,mul_sum,Pairing.interchange]
    apply sum_congr rfl
    intro i _
    apply cavg.congr
    intro z _
    rw [← cavg.mul]
    exact cavg.congr fun _ _ => mul_left_comm _ _ _
  rw [hx]
  apply (norm_sum_le _ _).trans
  have hn : 0 ≤ rectangle s q u w f x := rect_pos _ _ _ _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ η + η⁻¹*rectangle s q u w f x))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => of_second (split_cap hs q u w f x (b i) (c i)
    (fun z _ => hb i hi z) (fun y _ => hc i hi y)) hη

end DG
end FourTerm
