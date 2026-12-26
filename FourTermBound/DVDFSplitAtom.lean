module

public import FourTermBound.DVDFSplitSubsets
public import FourTermBound.DVDFEndBand
public import FourTermBound.DVDFPartMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

variable {s u : Finset β} {i : β}

def inside (P : Link Ω Ξ β α δ) (t : Finset β) (w : β → α) (y : β → δ) :=
  ∏ i ∈ t, P.entryAt i (w i) (y i)

omit [Fintype β] in
lemma inside_cut (P : Link Ω Ξ β α δ) (hu : u ⊆ t) (hs : s ⊆ P.s \ t)
    (hw : agrees P.X t w x) (hy : agrees P.Y t y q) :
    P.inside (u ∪ s) (P.X x) (P.Y q) =
      P.inside u w y * (P.cut t w y).inside s (P.X x) (P.Y q) := by
  unfold inside
  rw [prod_union (in_out hu hs)]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [hw _ (hu hi),hy _ (hu hi)]
  exact prod_congr rfl fun i hi => by
    simp only [cut,entryAt,pin,(mem_sdiff.mp (hs hi)).2,ite_false]

omit [Fintype β] in
lemma part_term (P : Link Ω Ξ β α δ) (hm : ∀ i, Full (P.μ i)) (hn : ∀ i, Full (P.ν i))
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms)
    (hu : u ⊆ t) (hs : s ⊆ P.s \ t) (a : Ω → ℝ) (b : Ξ → ℝ) :
    P.localTerm (u ∪ s) (part P.X a t w) (part P.Y b t y) =
      (prob P.μ t w*prob P.ν t y) * (P.inside u w y * (P.cut t w y).localTerm s a b) := by
  simp only [localTerm,mass,cut,restricted,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro q _
  by_cases he : agrees P.X t w x
  · by_cases hf : agrees P.Y t y q
    · have ht := inside_cut P hu hs he hf
      unfold inside at ht
      rw [part_eq hm hw,part_eq hn hy,ht]
      simp only [inside,cut,restricted]
      ring
    simp only [part,hf,ite_false,missed hf,mul_zero,zero_mul]
  simp only [part,he,ite_false,missed he,mul_zero,zero_mul]


end Link
end DF.Tensor
end FourTerm
