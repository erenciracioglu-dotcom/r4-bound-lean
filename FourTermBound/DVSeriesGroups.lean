module

public import FourTermBound.DVSeriesJoin
public import FourTermBound.DVCubeBlocks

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

variable {β : Type} (G : Blocks n m l)

variable {m' n' : ℕ} (H : Blocks n' m' l) (W : Progressions (n+n'))
  (σ : Fin m → ℝ) (τ : Fin m' → ℝ) (w : Fin (n+n') → Residue j q)
  (z : Words (Fin m ⊕ Fin m') j)

def first (f : Fin (n+n') → β) := fun i : Fin n => f (Fin.castAdd n' i)
def last (f : Fin (n+n') → β) := fun i : Fin n' => f (Fin.natAdd n i)

def joinedFamily (a : ℝ) :=
  (family G (head W) σ (first w) a).join (family H (tail W) τ (last w) a)

def joinedOutputs (Y : Table (n+n') j) :=
  outputs G σ (z ∘ Sum.inl) (first Y) * outputs H τ (z ∘ Sum.inr) (last Y)

lemma append_tags (Y : Table n j) (Z : Table n' j) :
    congruent q (Fin.append Y Z) = w ↔
      congruent q Y = first w ∧ congruent q Z = last w := by
  constructor
  · intro he
    rw [← he]
    simp [funext_iff,congruent,first,last]
  rintro ⟨h,h'⟩
  funext t
  cases t using Fin.addCases with
  | left i => simpa [first,congruent] using congrFun h i
  | right k => simpa [last,congruent] using congrFun h' k

lemma append_outputs (Y : Table n j) (Z : Table n' j) :
    (if congruent q (Fin.append Y Z) = w then joinedOutputs G H σ τ z (Fin.append Y Z) else 0) =
      (if congruent q Y = first w then outputs G σ (z ∘ Sum.inl) Y else 0) *
      (if congruent q Z = last w then outputs H τ (z ∘ Sum.inr) Z else 0) := by
  have he : first (Fin.append Y Z) = Y := funext fun i => Fin.append_left _ _ _
  have he' : last (Fin.append Y Z) = Z := funext fun i => Fin.append_right _ _ _
  simp only [append_tags,joinedOutputs,he,he',ite_mul,mul_ite,mul_zero,zero_mul,ite_and]
  split_ifs <;> rfl

theorem joined_assignment (a : ℝ) :
    cavg (cubes j W) (fun Y => if congruent q Y = w then joinedOutputs G H σ τ z Y else 0) =
      (joinedFamily G H W σ τ w a).original z := by
  rw [Count.split (n:=n) (m:=n'),joinedFamily,Bundle.join_original]
  simp only [append_outputs,cavg.mul,cavg.mul_right]
  exact congrArg₂ (· * ·) (assignment G _ _ _ _) (assignment H _ _ _ _)

end Series
end Cubes
end FourTerm
