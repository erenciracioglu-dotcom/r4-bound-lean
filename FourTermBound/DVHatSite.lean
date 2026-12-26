module

public import FourTermBound.DVHatInterpolation
public import FourTermBound.DVHatChange
public import FourTermBound.DVSitePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}

abbrev Slots (_A : Chart p w U) := Fin I.n ⊕ Fin d
abbrev Mark (A : Chart p w U) (q : ℕ) := Slots A → Hat.Label q

def position (A : Chart p w U) (x : Pt I.n) : Slots A → ℝ :=
  Sum.elim (fun i => normalized I x i/2) (normalizedError A x)

def residue (A : Chart p w U) (q : ℕ) (x : Pt I.n) : Slots A → ZMod q :=
  Sum.elim (fun i => (x i:ZMod q)) (fun i => (height A x i:ZMod q))

def anchor (A : Chart p w U) (M : ℕ) (x : Pt I.n) (v : Mark A q) :=
  Hat.tile M (residue A q x) (position A x) v

def innerSite (A : Chart p w U) (x : Pt I.n) :=
  ∀ i, |error A x i| ≤ chartWidth (B p) w/2

lemma residue_eq : residue A q x = residue A q y ↔ matchesAt A q x y := by
  constructor
  · intro he
    exact ⟨fun i => congrFun he (Sum.inl i),fun i => congrFun he (Sum.inr i)⟩
  intro he
  funext i
  cases i with
  | inl i => exact he.1 i
  | inr i => exact he.2 i

lemma anchor_cap (A : Chart p w U) (x : Pt I.n) (v : Mark A q) :
    0 ≤ anchor A M x v ∧ anchor A M x v ≤ 1 := Hat.range_tile _ _ _ _

include call in
lemma small_position (hx : x ∈ I.sites) (hi : innerSite A x) :
    ∀ i, |position A x i| ≤ 1/2 := by
  rintro (i|i)
  · change |normalized I x i / 2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := (I.mem x).mp hx i
    rw [normalized,abs_div,abs_of_nonneg (by exact_mod_cast h.1 : 0 ≤ (x i:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_one_of_le₀ (by exact_mod_cast h.2.le) (Nat.cast_nonneg _)
  change |normalizedError A x i| ≤ _
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  rw [normalizedError,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  linarith only [hi i]

include call in
lemma active_site [NeZero q] {v : Mark A q} (hM : 2 ≤ M)
    (hv : v ∈ Hat.family (Slots A) (Hat.labels M q)) (hx : anchor A M x v ≠ 0) :
    here A x := by
  have hw : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  intro i
  have h : |normalizedError A x i| ≤ 1 := Hat.support_tile hM hv hx (.inr i)
  rwa [normalizedError,abs_div,abs_of_pos hw,div_le_iff₀ hw,one_mul] at h

lemma shared_site {v : Mark A q} (hM : 0 < M)
    (hx : anchor A M x v ≠ 0) (hy : anchor A M y v ≠ 0) :
    matchesAt A q x y ∧ (∀ i, |normalized I x i-normalized I y i| ≤ 2/M) ∧
      (∀ i, |normalizedError A x i-normalizedError A y i| ≤ 2/M) := by
  have he := Hat.match_tile hM hx hy
  refine ⟨residue_eq.mp (funext fun i => (he i).1),?_,?_⟩
  · intro i
    have h : |normalized I x i/2-normalized I y i/2| ≤ 1/M := (he (.inl i)).2
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    rw [show (2:ℝ)/M = 2*(1/M) by ring]
    linarith only [h]
  intro i
  exact (he (.inr i)).2.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end LiftLaw
end DN
end FourTerm
