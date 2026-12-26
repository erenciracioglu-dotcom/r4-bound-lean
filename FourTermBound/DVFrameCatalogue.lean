module

public import FourTermBound.DVListedPartners

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Catalogue
open Stacked

def decode (p : (Fin k → Pt k) × Finset (Fin k)) : Frame k :=
  if h : (Matrix.of p.1).det ≠ 0 then ⟨Matrix.of p.1,h,p.2⟩ else Frame.start k

lemma undo (S : Frame k) : decode (fun i => S.M i,S.free) = S := by
  unfold decode
  split
  · rfl
  · rename_i h
    exact (h S.det).elim

def frames (k : ℕ) (L : ℝ) :=
  (tuples k (vectors k L) ×ˢ (univ : Finset (Fin k)).powerset).image decode

lemma listed {S : Frame k} (h : S.good L) : S ∈ frames k L := by
  refine mem_image.mpr ⟨(fun i => S.M i,S.free),mem_product.mpr ⟨?_,?_⟩,undo S⟩
  · exact tuples_mem.mpr fun i => vectors_mem (h i)
  exact mem_powerset.mpr (subset_univ _)

def frameCost (k : ℕ) (L : ℝ) := (k:ℝ)*(k*(3*L))+k*1

lemma frame_count (k : ℕ) (hl : 1 ≤ L) : ((frames k L).card:ℝ) ≤ exp (frameCost k L) := by
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product,Nat.cast_mul,card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,frameCost,exp_add,exp_nat_mul 1]
  exact mul_le_mul (tuples_card k (vectors_card k hl))
    (pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _) (by positivity)
    (exp_pos _).le

lemma active_frame (D : DJ.Expansion F (b^2)) (a : Pt m → ℝ) (g : Orbit m d k)
    (s : Finset (Pt m)) :
    ∃ S ∈ frames k (b^10), S.good (b^10) ∧
      (∀ z, S.space.mem z → z ∈ Signal.hidden D s a g.X g.Z) ∧
      ∀ i, i ∉ S.free → S.M i ∈ Signal.active D s a g.X g.Z (Signal.cutoff b) := by
  obtain ⟨S,hS⟩ := Signal.Selection.select (Signal.active D s a g.X g.Z (Signal.cutoff b))
  have hh : S.good (b^10) := by
    apply hS.uses.height (by positivity)
    intro u hu
    have he := (D.modes u (mem_filter.mp hu).1).small
    rw [← pow_mul] at he
    exact he
  exact ⟨S,listed hh,hh,hS.covers,hS.uses.2⟩

end Catalogue

end DH
end FourTerm
