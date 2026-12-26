module

public import FourTermBound.DVDASafe

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Model
open scoped Pointwise
variable {G : Type} [AddCommGroup G] {S T : Finset G}
  {p q n m d : ℕ} {x y z : G} {L H : G →+ ℤ}

variable {f : G →+ ℝ} {j : ℤ} {u v : ℝ}

lemma Safe.force (h : Safe q T f) (hz : z ∈ T) (hj : (j:ZMod q) = 0)
    (he : |f z-j| < 1) : z = 0 := by
  obtain ⟨l,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj
  rw [Int.cast_mul,Int.cast_natCast] at he
  exact h z hz l he

def bucket (u : ℝ) : Fin 16 :=
  ⟨⌊16 * Int.fract u⌋₊,Nat.floor_lt (by positivity) |>.mpr (by
    norm_num; linarith only [Int.fract_lt_one u])⟩

lemma bucket_bounds (u : ℝ) :
    ((bucket u).val:ℝ) ≤ 16 * Int.fract u ∧
    16 * Int.fract u < ((bucket u).val:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

lemma bucket_gap (he : bucket u = bucket v) :
    |u-v-((⌊u⌋:ℝ)-⌊v⌋)| ≤ 1/16 := by
  have hu := bucket_bounds u
  have hv := bucket_bounds v
  rw [he] at hu
  unfold Int.fract at hu hv
  rw [abs_le]
  constructor <;> linarith only [hu,hv]

def Batch (f : G →+ ℝ) (U : Finset G) := ∀ x ∈ U, ∀ y ∈ U, bucket (f x) = bucket (f y)

theorem batch (f : G →+ ℝ) (hs : S.Nonempty) :
    ∃ U ⊆ S, Batch f U ∧ S.card ≤ U.card*16 := by
  obtain ⟨U,hu,_,hc,hb⟩ := DG.Derivatives.large_part (fun x => bucket (f x)) hs
  rw [Fintype.card_fin] at hb
  exact ⟨U,hu,hc,hb⟩

end DA.Model
end FourTerm
