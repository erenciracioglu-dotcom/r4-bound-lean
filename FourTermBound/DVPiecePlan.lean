module

public import FourTermBound.DVChunks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}

structure Plan (V : Progressions n) (q M : ℕ) where
  large : 100 ≤ M
  step : 0 < q
  upper : q ≤ M
  group : ∀ i, Blocks (V.len i) q M

def plan (V : Progressions n) (hq : 0 < q) (hm : 100 ≤ M) (hu : q ≤ M) : Plan V q M :=
  ⟨hm,hq,hu,fun i => split (V.len i) hm hq hu⟩

namespace Plan
variable (P : Plan V q M) {x y : Fin n → ℕ}

def starts := Fintype.piFinset fun i => (P.group i).starts

def piece (x : Fin n → ℕ) : Progressions n where
  step := V.step*q
  positive := Nat.mul_pos V.positive P.step
  base i := V.base i + V.step * (x i:ℤ)
  len i := (P.group i).len
  nonempty i := (P.group i).positive

lemma at_start (hx : x ∈ P.starts) (i) : x i ∈ (P.group i).starts :=
  Fintype.mem_piFinset.mp hx i

lemma index {i : Fin n} {z : ℤ} (hz : z ∈ (P.piece x).axis i) :
    ∃ r : ℕ, r < (P.group i).len ∧ V.base i + (V.step:ℤ)*(x i+q*r:ℕ) = z := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  change r < ((P.group i).len:ℤ) at hu
  refine ⟨r.toNat,by omega,?_⟩
  simp only [piece,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hl]
  ring

lemma inside (hx : x ∈ P.starts) : (P.piece x).support ⊆ V.support := by
  intro z hz
  rw [V.mem_support]
  intro i
  obtain ⟨r,hr,he⟩ := P.index (((P.piece x).mem_support z).mp hz i)
  have ht : x i+q*r < V.len i := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hr)) _)
    ((P.group i).last _ (P.at_start hx i))
  exact mem_image.mpr ⟨(x i+q*r:ℕ),mem_Ico.mpr ⟨by omega,by exact_mod_cast ht⟩,he⟩

lemma apart_axis (hx : x ∈ P.starts) (hy : y ∈ P.starts)
    {i : Fin n} {z : ℤ} (hz : z ∈ (P.piece x).axis i)
    (hw : z ∈ (P.piece y).axis i) : x i = y i := by
  obtain ⟨r,hr,he⟩ := P.index hz
  obtain ⟨s,hs,he'⟩ := P.index hw
  have ht : x i + q*r = y i + q*s := by
    have hl : (V.step:ℤ) ≠ 0 := by exact_mod_cast V.positive.ne'
    exact_mod_cast mul_left_cancel₀ hl (add_left_cancel (he.trans he'.symm))
  have hd : (q:ℤ) ∣ (x i:ℤ)-y i := by
    refine ⟨(s:ℤ)-r,?_⟩
    have hu := congrArg (Nat.cast : ℕ → ℤ) ht
    push_cast at hu
    linarith only [hu]
  have h₁ := Nat.mul_le_mul_left q hs.le
  have h₂ := Nat.mul_le_mul_left q hr.le
  rcases (P.group i).disjoint _ (P.at_start hx i) _ (P.at_start hy i)
    hd (by omega) (by omega) with h | ⟨h,_⟩
  · exact h
  rw [show r = 0 by omega,show s = 0 by omega] at ht
  simpa using ht

theorem distinct :
    (P.starts:Set (Fin n → ℕ)).PairwiseDisjoint fun x => (P.piece x).support := by
  intro x hx y hy hne
  exact disjoint_left.mpr fun z hz hw => hne (funext fun i =>
    P.apart_axis hx hy (((P.piece x).mem_support z).mp hz i)
      (((P.piece y).mem_support z).mp hw i))

end Plan
end DN.Parts
end FourTerm
