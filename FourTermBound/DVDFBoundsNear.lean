module

public import FourTermBound.DVDFGroupOrbit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
open Tensor
variable {β Ω : Type} [DecidableEq β] [AddCommGroup Ω]
  {X : Ω → β → Ω} {F : β → Finset Ω} {T : Finset Ω} {k : ℕ} {ε : ℝ}

variable {Ξ : Type} [AddCommGroup Ξ] {S : Finset Ξ} {y : Ω} {z : Ξ} {δ : ℝ}

omit [AddCommGroup Ω] [AddCommGroup Ξ] in
lemma avg_pair (T : Finset Ω) (S : Finset Ξ) (f : Ω × Ξ → ℝ) :
    avg (T ×ˢ S) f = avg T (fun x => avg S (fun y => f (x,y))) := by
  rw [avg,card_product,Nat.cast_mul,sum_product]
  simp only [avg,div_eq_mul_inv,← sum_mul,mul_inv]
  ring

lemma raise (h : Tensor.Near (uniform T) y ε) (he : ε ≤ δ) :
    Tensor.Near (uniform T) y δ :=
  fun g M hm => (h g M hm).trans (mul_le_mul_of_nonneg_right he
    ((abs_nonneg _).trans (hm 0)))

lemma near_map (h : Tensor.Near (uniform T) y ε) (f : Ω → Ξ)
    (hf : ∀ x, f (x+y) = f x + z) (hg : ∀ g : Ξ → ℝ, avg S g = avg T (fun x => g (f x))) :
    Tensor.Near (uniform S) z ε := by
  intro g M hm
  have ht := h (fun x => g (f x)) M (fun _ => hm _)
  simp only [unif,hf] at ht
  rw [unif,unif,hg,hg (fun x => g (x+z))]
  exact ht

lemma near_pair (ht : T.Nonempty) (hs : S.Nonempty)
    (hy : Tensor.Near (uniform T) y ε) (hz : Tensor.Near (uniform S) z δ) :
    Tensor.Near (uniform (T ×ˢ S)) (y,z) (ε+δ) := by
  intro g M hm
  have hA := hy (fun x => avg S (fun q => g (x,q))) M
    (fun x => avg.abs_le hs (fun q _ => hm _))
  rw [unif,unif] at hA
  have hD : |avg T (fun x => avg S (fun q => g (x+y,q))) -
      avg T (fun x => avg S (fun q => g (x+y,q+z)))| ≤ δ*M := by
    rw [← avg.sub]
    apply avg.abs_le ht
    intro x _
    have he := hz (fun q => g (x+y,q)) M (fun q => hm _)
    rwa [unif,unif] at he
  rw [unif,unif,avg_pair,avg_pair,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hA hD)


end DF.Residues
end FourTerm
