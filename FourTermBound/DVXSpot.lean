module

public import FourTermBound.DVXAtoms

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid
namespace DX
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- A function on the group carried by a finite set of lattice points: the
values `φ v` are placed at the points `s v`. -/
def spot (s : Pt d → G) (B : Finset (Pt d)) (φ : Pt d → ℂ) (y : G) : ℂ :=
  ∑ v ∈ B, if s v = y then φ v else 0

/-- The correlation of a spot with its own translate, in the lattice
coordinates. No injectivity is needed. -/
lemma spot_pair (s : Pt d → G) (B : Finset (Pt d)) (φ : Pt d → ℂ) (ω : G → ℂ) (k : G) :
    ∑ y, conj (spot s B φ y) * spot s B φ (y+k) * ω y =
      ∑ v ∈ B, ∑ v' ∈ B,
        if s v' = s v + k then conj (φ v) * φ v' * ω (s v) else 0 := by
  have h1 (y : G) : conj (spot s B φ y) * spot s B φ (y+k) * ω y =
      ∑ v ∈ B, ∑ v' ∈ B, if s v = y then
        (if s v' = y + k then conj (φ v) * φ v' * ω y else 0) else 0 := by
    unfold spot
    rw [map_sum,sum_mul,sum_mul]
    apply sum_congr rfl
    intro v _
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro v' _
    by_cases h : s v = y <;> by_cases h' : s v' = y + k <;> simp [h,h']
  rw [sum_congr rfl fun y _ => h1 y,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro v' _
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]

/-- If the correlation of a spot with its translate by `k` does not vanish,
then `k` is a difference of two of its points. -/
lemma spot_meet (s : Pt d → G) (B : Finset (Pt d)) (φ : Pt d → ℂ) (ω : G → ℂ) (k : G)
    (h : ∑ y, conj (spot s B φ y) * spot s B φ (y+k) * ω y ≠ 0) :
    ∃ v ∈ B, ∃ v' ∈ B, s v' = s v + k := by
  by_contra hc
  push Not at hc
  apply h
  rw [spot_pair]
  apply sum_eq_zero
  intro v hv
  apply sum_eq_zero
  intro v' hv'
  exact ite_eq_right (hc v hv v' hv')

/-- The correlation of a spot on a progression with its translate by a
progression step, when the progression is injectively parameterized on a
set that contains the box and its translate. -/
lemma spot_shift (Λ : Pt d →+ G) (c : G) (B : Finset (Pt d)) (T : Set (Pt d))
    (hinj : Set.InjOn Λ T) (hB : ∀ v ∈ B, v ∈ T) (l : Pt d) (hl : ∀ v ∈ B, v + l ∈ T)
    (φ : Pt d → ℂ) (ω : G → ℂ) :
    ∑ y, conj (spot (fun v => c + Λ v) B φ y) * spot (fun v => c + Λ v) B φ (y + Λ l) * ω y =
      ∑ v ∈ B, if v + l ∈ B then conj (φ v) * φ (v + l) * ω (c + Λ v) else 0 := by
  rw [spot_pair]
  apply sum_congr rfl
  intro v hv
  have e : ∀ v' ∈ B, (if c + Λ v' = c + Λ v + Λ l then
        conj (φ v) * φ v' * ω (c + Λ v) else 0) =
      if v' = v + l then conj (φ v) * φ v' * ω (c + Λ v) else 0 := by
    intro v' hv'
    have hiff : c + Λ v' = c + Λ v + Λ l ↔ v' = v + l := by
      constructor
      · intro he
        rw [add_assoc,← map_add] at he
        exact hinj (hB v' hv') (hl v hv) (add_left_cancel he)
      · intro he
        rw [he,map_add,add_assoc]
    by_cases hc : v' = v + l
    · rw [ite_eq_left hc,ite_eq_left (hiff.mpr hc)]
    · rw [ite_eq_right hc,ite_eq_right (fun h => hc (hiff.mp h))]
  rw [sum_congr rfl e,sum_ite_eq']

end DX
end FourTerm
