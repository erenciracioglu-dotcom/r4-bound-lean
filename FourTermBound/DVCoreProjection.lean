module

public import FourTermBound.DVRationalGap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

namespace System
variable {r : ℕ} (F : System P n)


/-- Integral projection onto the kernel of the input linear map. -/
def core := F.rest F.z

lemma core_def (x : V d) : F.core x = x - ∑ i, F.L i x • point (F.z i) :=
  F.rest_def _ _

lemma cancel (x : V d) : P (F.core x) = 0 := F.kill _ (fun _ => rfl) x

lemma core_fixed (hx : P x = 0) : F.core x = x := by
  simp only [core_def,fun i => F.zero i hx,zero_smul,sum_const_zero,sub_zero]

lemma core_col (i) : F.core (point (F.z i)) = 0 := F.at_z _ (fun _ => rfl) i

lemma core_sq (x : V d) : F.core (F.core x) = F.core x := F.core_fixed (F.cancel x)

lemma core_range : F.core.range = P.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact F.cancel x
  exact fun x hx => ⟨x,F.core_fixed hx⟩

lemma core_dim : finrank ℝ ↥F.core.range + finrank ℝ ↥P.range = d := by
  rw [F.core_range,add_comm,P.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_fin]

lemma core_gap : Gap F.core := integral_gap (F.rest_integer F.z)

def row (i : Fin n) (j : Fin d) : ℤ := (F.integral i (unit j)).choose

lemma row_at (i : Fin n) (x : V d) : rowValue (F.row i) x = F.L i x := by
  conv_rhs => rw [← units x,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  exact congrArg (x j * ·) (F.integral i (unit j)).choose_spec.symm

def combine (b : Pt n) : Pt d := fun j => ∑ i, b i * F.z i j

lemma combine_eq (b : Pt n) : point (F.combine b) = ∑ i, (b i:ℝ) • point (F.z i) := by
  funext j
  simp [point,combine,Finset.sum_apply]

lemma combine_at (b : Pt n) (i) : F.L i (point (F.combine b)) = (b i:ℝ) := by
  rw [combine_eq,map_sum]
  simp [map_smul,smul_eq_mul,F.dual]

lemma combine_zero (b : Pt n) : F.core (point (F.combine b)) = 0 := by
  simp only [combine_eq,map_sum,map_smul,core_col,smul_zero,sum_const_zero]

variable (G : System F.core r)

lemma units_onto (b : Pt n) (c : Pt r) : ∃ h : Pt d,
    (∀ i, F.L i (point h) = (b i:ℝ)) ∧ (∀ i, G.L i (point h) = (c i:ℝ)) := by
  obtain ⟨z,hz⟩ := F.rest_integer F.z (G.combine c)
  change F.core _ = _ at hz
  refine ⟨F.combine b + z,?_⟩
  have he : point (F.combine b + z) = point (F.combine b) + F.core (point (G.combine c)) := by
    rw [hz]
    funext j
    simp [point]
  rw [he]
  constructor
  · intro i
    rw [map_add,combine_at,F.zero _ (F.cancel _),add_zero]
  intro i
  apply Eq.trans _ (G.combine_at c i)
  apply G.equal
  rw [map_add,combine_zero,core_sq,zero_add]

end System

theorem systems (W : Kernel d) : ∃ n r, r+n = d ∧
    ∃ F : System (perp W) n, Nonempty (System F.core r) := by
  obtain ⟨F⟩ := system (perp_gap W)
  exact ⟨_,_,F.core_dim,F,system F.core_gap⟩

end Lattice
end DL
end FourTerm
