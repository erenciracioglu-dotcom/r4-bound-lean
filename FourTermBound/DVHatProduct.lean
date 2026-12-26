module

public import FourTermBound.DVHatLabel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Hat
open Cubes.Count
variable {M j q : ℕ} {x y a b h r : ℝ} {k : ℤ}

variable {ι : Type} [Fintype ι] {β : Type} {U : Finset β} {f : ι → β → ℝ}

def family (ι : Type) [Fintype ι] (U : Finset β) := Fintype.piFinset (fun _ : ι => U)

lemma count (ι : Type) [Fintype ι] (U : Finset β) :
    (family ι U).card = U.card^Fintype.card ι := by
  simp [family,Fintype.card_piFinset]

lemma nonzero {f : ι → ℝ} (h : ∏ i, f i ≠ 0) (i : ι) : f i ≠ 0 :=
  fun he => h (prod_eq_zero (mem_univ i) he)

lemma capped (hf : ∀ i k, 0 ≤ f i k) (hb : ∀ i, ∑ k ∈ U, f i k ≤ 1) :
    ∑ v ∈ family ι U, ∏ i, f i (v i) ≤ 1 := by
  rw [family,← prod_univ_sum (fun _ : ι => U) f]
  exact prod_le_one₀ (fun i _ => sum_nonneg fun k _ => hf i k) (fun i _ => hb i)

lemma partition (hf : ∀ i, ∑ k ∈ U, f i k = 1) :
    ∑ v ∈ family ι U, ∏ i, f i (v i) = 1 := by
  rw [family,← prod_univ_sum (fun _ : ι => U) f]
  exact prod_eq_one fun i _ => hf i

def tile (M : ℕ) (s : ι → ZMod q) (x : ι → ℝ) (u : ι → Label q) :=
  ∏ i, basis M (s i) (x i) (u i)

variable {X Y : ι → ℝ} {s t : ι → ZMod q} {u : ι → Label q}

lemma range_tile (M : ℕ) (s : ι → ZMod q) (X : ι → ℝ) (u : ι → Label q) :
    0 ≤ tile M s X u ∧ tile M s X u ≤ 1 :=
  ⟨prod_nonneg fun _ _ => positive _ _ _ _,
    prod_le_one₀ (fun _ _ => positive _ _ _ _) (fun _ _ => bounded _ _ _ _)⟩

lemma total_tile [NeZero q] (M : ℕ) (s : ι → ZMod q) (X : ι → ℝ) :
    ∑ u ∈ family ι (labels M q), tile M s X u ≤ 1 :=
  capped (f:=fun i => basis M (s i) (X i)) (fun _ _ => positive _ _ _ _)
    (fun _ => (total _ _ _).trans_le (sum_cap _ _))

lemma partition_tile [NeZero q] (M : ℕ) (s : ι → ZMod q) (hX : ∀ i, |X i| ≤ 1/2) :
    ∑ u ∈ family ι (labels M q), tile M s X u = 1 :=
  partition (f:=fun i => basis M (s i) (X i))
    (fun i => (total _ _ _).trans (sum_one M (hX i)))

lemma support_tile [NeZero q] (hM : 2 ≤ M) (hu : u ∈ family ι (labels M q))
    (hx : tile M s X u ≠ 0) (i : ι) : |X i| ≤ 1 :=
  supported hM (Fintype.mem_piFinset.mp hu i) (nonzero hx i)

lemma match_tile (hM : 0 < M) (hx : tile M s X u ≠ 0) (hy : tile M t Y u ≠ 0) (i : ι) :
    s i = t i ∧ |X i-Y i| ≤ 1/M :=
  match_basis hM (nonzero hx i) (nonzero hy i)

end Cubes.Hat
end FourTerm
