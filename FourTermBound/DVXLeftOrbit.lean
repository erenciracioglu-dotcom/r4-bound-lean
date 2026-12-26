module

public import FourTermBound.DVXLeftConst
public import FourTermBound.DVXWindowMiddle

@[expose] public section

/-!
# The left factor of the reassembled product as an orbit in the index variables

Written by Claude (step C7 for `SampleContacts`, part a4 of the plan in the
work log). The left piece of the reassembled product of a window is the left
factor of the window coordinates times the stacked inserted map at

  inverse S (slow parts) + constant of the stacked variable
    + whole-number shift + c.

With the whole-number shift `constShift` the constant becomes `constFract`
(`const_round`), and the piece is one of Astra's polynomial patterns in the
kept indices and the frozen variables: `leftOrbit`, a product of the gap
orbit, the left orbit of the `Top` structure, and the sum of a stacked orbit
(for the slow parts and `c`) and a pattern with constant horizontal part and
a central part of degree two in the frozen variables whose coefficients lie
between zero and one. `leftOrbit_at` is the identity at every point.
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
open DN DN.Groups DI.Sample

variable {n m m' d k M : ℕ}

/-- The sum of two orbits, coordinate by coordinate (not the group product). -/
def sumOrbit (g h : Orbit n d k) : Orbit n d k where
  X x := g.X x + h.X x
  Z x := g.Z x + h.Z x
  aff j := (g.aff j).add (h.aff j)
  quad j := (g.quad j).add (h.quad j)

lemma sumOrbit_at (g h : Orbit n d k) (x : Pt n) :
    DH.pointAt (sumOrbit g h) x = DH.pointAt g x + DH.pointAt h x := rfl

lemma quadFract_quadratic (Q : Quad n) : Quadratic (fun x => quadFract Q x) :=
  ⟨⟨Int.fract Q.c,fun i => Int.fract (Q.l i),fun i j => Int.fract (Q.q i j)⟩,fun _ => rfl⟩

/-- A pattern with a constant horizontal part and a central part that is a
polynomial with coefficients between zero and one in the frozen variables. -/
def constOrbit (h₀ : Vec d) (Qf : Fin k → Quad m') : Orbit (m + m') d k where
  X _ := h₀
  Z x := fun i => quadFract (Qf i) (frozenPart x)
  aff _ := FourTerm.Affine.const _
  quad i := (quadFract_quadratic (Qf i)).substitute (φ := frozenPart)
    (fun t => FourTerm.Affine.coord (Fin.natAdd m t))

section left
variable {J : Box} {Ls : ℝ} {g₀ : Fin M → Pt J.n → ℝ}

/-- The slow parts of the agreement of the pivot rows, in the index
variables. -/
def errVec (R : ∀ j, Phase.Parts J Ls (g₀ j)) (α : Fin M → ℝ) (β : Fin M → Fin m' → ℝ)
    (x : Pt (J.n + m')) : Vec M :=
  fun j => Phase.error R (keptPart x) j + fracPart (α j) (β j) (frozenPart x)

lemma errVec_coordinates (R : ∀ j, Phase.Parts J Ls (g₀ j)) (α : Fin M → ℝ)
    (β : Fin M → Fin m' → ℝ) : Phase.Coordinates (errVec R α β) := by
  intro j
  have h1 : FourTerm.Affine (fun x : Pt (J.n + m') => Phase.error R (keptPart x) j) :=
    ((R j).aff).substitute (φ := keptPart)
      (fun i => FourTerm.Affine.coord (Fin.castAdd m' i))
  have h2 : FourTerm.Affine
      (fun x : Pt (J.n + m') => fracPart (α j) (β j) (frozenPart x)) := by
    have e : (fun x : Pt (J.n + m') => fracPart (α j) (β j) (frozenPart x)) =
        fun x => Int.fract (α j) + ∑ t ∈ Finset.univ,
          Int.fract (β j t) * ((x (Fin.natAdd J.n t) : ℤ) : ℝ) := rfl
    rw [e]
    exact (FourTerm.Affine.const _).add (FourTerm.Affine.sum Finset.univ _ fun t =>
      (FourTerm.Affine.coord (Fin.natAdd J.n t)).mul_left _)
  show FourTerm.Affine (fun x : Pt (J.n + m') =>
    Phase.error R (keptPart x) j + fracPart (α j) (β j) (frozenPart x))
  exact h1.add h2

end left

section orbit
variable {J : Box} {Ls : ℝ} {g₀ : Fin (d + k * (m' + 1)) → Pt J.n → ℝ}

/-- The left piece of the reassembled product as an orbit in the kept
indices and the frozen variables. -/
def leftOrbit (G : Law d k) (Rr Cc : Orbit (J.n + m') d k) (e : Orbit J.n d k) (q : ℕ)
    (K₀ : Vec d →ₗ[ℝ] Vec d) (θ₀ : Vec d) (S : DK.Frame (d + k * (m' + 1)))
    (R : ∀ j, Phase.Parts J Ls (g₀ j)) (α : Fin (d + k * (m' + 1)) → ℝ)
    (β : Fin (d + k * (m' + 1)) → Fin m' → ℝ) (c : Vec (d + k * (m' + 1))) :
    Orbit (J.n + m') d k :=
  DH.product G (DH.product G (gapOrbit Rr Cc) (liftKept e))
    (sumOrbit
      (stackOrbit q K₀ (fun x : Pt (J.n + m') => frozenPart x)
        (fun t => FourTerm.Affine.coord (Fin.natAdd J.n t))
        (((errVec_coordinates R α β).through (Signal.Selection.inverse S)).add
          (Phase.Coordinates.const c)))
      (constOrbit (K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ₀ i)))
        (fun i => lowerQuad G Rr Cc i)))

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d}

/-- The points of the left orbit: the left factor of the window times the
stacked inserted map at the left variable with the whole-number shift
`constShift`. -/
theorem leftOrbit_at (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀)
    (Rr Cc : Orbit (J.n + m') d k) (e : Orbit J.n d k) (q : ℕ) (θ : Pt J.n → Vec d)
    (S : DK.Frame (d + k * (m' + 1))) (R : ∀ j, Phase.Parts J Ls (g₀ j))
    (α : Fin (d + k * (m' + 1)) → ℝ) (β : Fin (d + k * (m' + 1)) → Fin m' → ℝ)
    (c : Vec (d + k * (m' + 1))) (v : Pt J.n) (z : Pt m') :
    DH.pointAt (leftOrbit F.G Rr Cc e q K₀ (θ 0) S R α β c) (Fin.append v z) =
      F.G.prod (F.G.prod ((gapOrbit Rr Cc).X (Fin.append v z),0) (DH.pointAt e v))
        ((stackInsertion z q hi).J
          (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) +
            stackVar F.G Rr Cc q θ 0 z + asReal (constShift F.G Rr Cc q (θ 0) z) + c)) := by
  have e1 : frozenPart (Fin.append v z) = z := frozenPart_append v z
  have e2 : Signal.Selection.inverse S (errVec R α β (Fin.append v z)) +
      stackVar F.G Rr Cc q θ 0 z + asReal (constShift F.G Rr Cc q (θ 0) z) + c =
      (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c) +
        constFract F.G Rr Cc q (θ 0) z := by
    rw [← const_round F.G Rr Cc q θ z]
    abel
  have key : DH.pointAt (leftOrbit F.G Rr Cc e q K₀ (θ 0) S R α β c) (Fin.append v z) =
      F.G.prod
        (F.G.prod ((gapOrbit Rr Cc).X (Fin.append v z),0)
          (DH.pointAt (liftKept e) (Fin.append v z)))
        ((stackInsertion (frozenPart (Fin.append v z)) q hi).J
            (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c) +
          (K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ 0 i)),
            fun i => quadFract (lowerQuad F.G Rr Cc i) (frozenPart (Fin.append v z)))) :=
    rfl
  rw [key,e1,liftKept_at,e2,
    (stackInsertion z q hi).J.map_add
      (Signal.Selection.inverse S (errVec R α β (Fin.append v z)) + c)
      (constFract F.G Rr Cc q (θ 0) z),
    stack_constFract hi Rr Cc q (θ 0) z]

end orbit

end DX
end FourTerm
