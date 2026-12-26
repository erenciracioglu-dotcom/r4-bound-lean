module

public import FourTermBound.DVSeriesGrid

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

lemma cover_small {α β : Type} [DecidableEq β] {u : Finset α} {v : α → Finset β}
    (hs : ∀ i ∈ u, ((v i).card:ℝ) ≤ t) :
    ((u.biUnion v).card:ℝ) ≤ u.card*t := by
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=u) (t:=v))
  rw [Nat.cast_sum] at hi
  exact hi.trans ((sum_le_sum hs).trans (by simp))

def arcs (M : ℕ) (S A : ℝ) := (grid M).filter fun x : ℤ => Approx S A ((x:ℝ)/M)

lemma arc_count (hS : 1 ≤ S) (hM : 0 < M) (hD : (M:ℝ) ≤ D*S)
    (hA : 1 ≤ A) (hd : 1 ≤ D) :
    ((arcs M S A).card:ℝ) ≤ 15*D*A^3 := by
  let u := Icc 1 ⌊A⌋₊
  let v := band ⌊2*A⌋₊
  have hu : (u.card:ℝ) ≤ A := by
    simp only [u,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith)
  have hv : (v.card:ℝ) ≤ 5*A := by
    rw [band_size]
    push_cast
    linarith only [hA,Nat.floor_le (show 0 ≤ 2*A by linarith)]
  have he : arcs M S A ⊆ u.biUnion (fun q => v.biUnion (near M S A q)) := by
    intro x hx
    obtain ⟨hi,q,z,hq,hq',he⟩ := mem_filter.mp hx
    have hh : x ∈ near M S A q z := mem_filter.mpr ⟨hi,he⟩
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hq'⟩,
      mem_biUnion.mpr ⟨z,near_num hS hM hh hq',hh⟩⟩
  have hq (q) (hq : q ∈ u) := cover_small (u:=v) (v:=near M S A q)
    fun z _ => near_small hS hM hD hA hd (mem_Icc.mp hq).1 z
  apply ((Nat.cast_le.mpr (card_le_card he)).trans (cover_small hq)).trans
  have ha : 0 ≤ A := by linarith
  have hdd : 0 ≤ D := by linarith
  calc
    _ ≤ A * (5*A * (3*D*A)) := by gcongr
    _ = _ := by ring

end Series
end Cubes
end FourTerm
