module

public import FourTermBound.DVXLeftOrbit
public import FourTermBound.DVXLeftRange

@[expose] public section

/-!
# The left orbit as a product of four parts, and its size

Written by Claude (step C7 for `SampleContacts`, part C7b, the bounds).
`leftOrbit_split` writes a point of the left orbit of a window as
`(x₁ * x₂) * (j₁ + j₂)`: the gap of the two lower orbits, the point of the
orbit `e`, the stacked inserted map at the bounded part of the left
variable, and the image of the rounded constant. `left_orbit_bound` then
bounds both parts of the point by an exponential divided by four when the
four parts lie in one range (`left_range`). The four ranges are the
statements `rounded_gap_bound`, the field `small` of the structure `Top`,
`insert_range` with `left_var_bound`, and `const_range`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

variable {m' d k : ℕ} {J : Box} {Ls : ℝ} {g₀ : Fin (d + k * (m' + 1)) → Pt J.n → ℝ}
variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {b : ℝ}

/-- A point of the left orbit as a product of two points times a sum of
two points. -/
theorem leftOrbit_split (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (Rr Cc : Orbit (J.n + m') d k) (e : Orbit J.n d k) (q : ℕ) (θ : Pt J.n → Vec d)
    (S : DK.Frame (d + k * (m' + 1))) (R : ∀ j, Phase.Parts J Ls (g₀ j))
    (α : Fin (d + k * (m' + 1)) → ℝ) (β : Fin (d + k * (m' + 1)) → Fin m' → ℝ)
    (c : Vec (d + k * (m' + 1))) (v : Pt J.n) (z : Pt m') :
    DH.pointAt (leftOrbit F.G Rr Cc e q K₀ (θ 0) S R α β c) (Fin.append v z) =
      F.G.prod (F.G.prod ((gapOrbit Rr Cc).X (Fin.append v z),0) (DH.pointAt e v))
        ((stackInsertion z q hi).J
            (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c) +
          (K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ 0 i)),
            fun i => quadFract (lowerQuad F.G Rr Cc i) z)) := by
  have e2 : Signal.Selection.inverse S (errVec R α β (Fin.append v z)) +
      stackVar F.G Rr Cc q θ 0 z + asReal (constShift F.G Rr Cc q (θ 0) z) + c =
      (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c) +
        constFract F.G Rr Cc q (θ 0) z := by
    rw [← const_round F.G Rr Cc q θ z]
    abel
  rw [leftOrbit_at hi Rr Cc e q θ S R α β c v z,e2,
    (stackInsertion z q hi).J.map_add
      (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c)
      (constFract F.G Rr Cc q (θ 0) z),
    stack_constFract hi Rr Cc q (θ 0) z]

/-- Both parts of a point of the left orbit are bounded by an exponential
divided by four when its four parts lie in one range. -/
theorem left_orbit_bound (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (hf : Data F b)
    (Rr Cc : Orbit (J.n + m') d k) (e : Orbit J.n d k) (q : ℕ) (θ : Pt J.n → Vec d)
    (S : DK.Frame (d + k * (m' + 1))) (R : ∀ j, Phase.Parts J Ls (g₀ j))
    (α : Fin (d + k * (m' + 1)) → ℝ) (β : Fin (d + k * (m' + 1)) → Fin m' → ℝ)
    (c : Vec (d + k * (m' + 1))) (v : Pt J.n) (z : Pt m') {Rg H₁ H₂ : ℝ} (hb : b ≤ Rg)
    (h1 : Bounded ((gapOrbit Rr Cc).X (Fin.append v z)) (exp Rg))
    (h2 : Phase.InRange (DH.pointAt e v) Rg)
    (h3 : Phase.InRange ((stackInsertion z q hi).J
      (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c)) Rg)
    (h4 : Phase.InRange ((K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ 0 i)),
      fun i => quadFract (lowerQuad F.G Rr Cc i) z) : Signal.Pair d k) Rg)
    (hH₁ : 8*(Rg+1) ≤ H₁) (hH₂ : 8*H₁ ≤ H₂) :
    Bounded (DH.pointAt (leftOrbit F.G Rr Cc e q K₀ (θ 0) S R α β c) (Fin.append v z)).1
        (exp H₂/4) ∧
      Bounded (DH.pointAt (leftOrbit F.G Rr Cc e q K₀ (θ 0) S R α β c) (Fin.append v z)).2
        (exp H₂/4) := by
  have h0 : Phase.InRange
      (((gapOrbit Rr Cc).X (Fin.append v z),0) : Signal.Pair d k) Rg := by
    refine ⟨h1,fun j => ?_⟩
    show |(0:ℝ)| ≤ exp Rg
    rw [abs_zero]
    exact (exp_pos Rg).le
  rw [leftOrbit_split hi Rr Cc e q θ S R α β c v z]
  exact left_range hf hb h0 h2 h3 h4 hH₁ hH₂

end DX
end FourTerm
