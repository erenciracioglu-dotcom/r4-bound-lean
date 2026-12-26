module

public import FourTermBound.DVPointTable
public import FourTermBound.DVSitePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Series
open Cubes.Count Grid Smoothing DM
variable {n a l q : ℕ} (G : Blocks n a l) (v : Pt n) (Y : Fin a → Pos 0 → ℤ)
  (z : Pt a) (s : Vec a)

lemma card_root : Fintype.card (Pos 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨Cubes.Count.root 0,pos_empty⟩

lemma poly_dot (ho : G.offset = 0) (i : Fin a) :
    poly (pack G (dotTable v) i) (Cubes.Count.root 0) = G.products v i := by
  simpa [result,atFace,Cubes.Count.root,pack,dotTable,Blocks.products,ho] using
    poly_read (pack G (dotTable v) i) ∅

lemma outputs_dot (ho : G.offset = 0) (hy : ∀ i, Y i (Cubes.Count.root 0) = z i) :
    outputs G s Y (dotTable v) =
      if G.products v = z then (massFactor s:ℂ) else 0 := by
  have h (i : Fin a) : poly (pack G (dotTable v) i) = Y i ↔ G.products v i = z i := by
    rw [← poly_dot G v ho i,← hy i]
    constructor
    · intro hh
      rw [hh]
    intro hh
    funext k
    rw [pos_empty k]
    exact hh
  simp only [outputs,literal,h,card_root,pow_one]
  split
  next he => simp [he,massFactor,Complex.ofReal_prod]
  next he =>
    obtain ⟨i,hi⟩ : ∃ i, G.products v i ≠ z i := by
      by_contra! hc
      exact he (funext hc)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end Cubes.Series
end FourTerm
