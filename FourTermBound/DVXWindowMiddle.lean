module

public import FourTermBound.DVXStackOrbit
public import FourTermBound.DVXRightTerms
public import FourTermBound.DVXWindowContact

@[expose] public section

/-!
# The middle factor of the reassembled product of a window

Written by Claude (step C7 for `SampleContacts`, part a5 of the plan in the
work log). The middle piece of the reassembled product of `window_contact`
is, at a point `y` of the block, the fixed pattern of section 2 at the site
of `y`, times the stacked inserted map of `y` at the pivot inverse of the
partner frequencies read at the site. It depends on `y` only through the
site and through the frozen variables. `middleOrbit` is this piece as one of
Astra's polynomial patterns in the site and the frozen variables
(`middleOrbit_at`); `middle_factor` turns it into one of Astra's factors in
the site and the labels, where a label is a frozen coordinate of the point
itself and the base of the block is subtracted inside. `window_middle_factor`
is the statement for the window: one factor, the same for all points of the
block, evaluated at the site of the point and at its frozen coordinates.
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

variable {n m m' d k N : ℕ}

lemma keptPart_append (i : Pt n) (z : Pt m') : keptPart (Fin.append i z) = i := by
  funext t
  simp only [keptPart,Fin.append_left]

lemma frozenPart_append (i : Pt n) (z : Pt m') : frozenPart (Fin.append i z) = z := by
  funext t
  simp only [frozenPart,Fin.append_right]

lemma asReal_append (i : Pt n) (z : Pt m') :
    Fin.append (asReal i) (asReal z) = asReal (Fin.append i z) := by
  funext t
  cases t using Fin.addCases with
  | left a => simp only [Fin.append_left,asReal]
  | right a => simp only [Fin.append_right,asReal]

/-- The partner frequencies read at a site. -/
def siteVec {M : ℕ} (ξ : Fin M → Fin n → ℝ) (i : Pt n) : Vec M :=
  fun j => ∑ t, ξ j t * (i t : ℝ)

lemma siteVec_coordinates {M : ℕ} (ξ : Fin M → Fin n → ℝ) :
    Phase.Coordinates (fun x : Pt (n + m') => siteVec ξ (keptPart x)) := by
  intro j
  have e : (fun x : Pt (n + m') => siteVec ξ (keptPart x) j) =
      fun x => ∑ t ∈ Finset.univ, ξ j t * ((x (Fin.castAdd m' t) : ℤ) : ℝ) := rfl
  show FourTerm.Affine (fun x : Pt (n + m') => siteVec ξ (keptPart x) j)
  rw [e]
  exact FourTerm.Affine.sum Finset.univ _ fun t =>
    (FourTerm.Affine.coord (Fin.castAdd m' t)).mul_left (ξ j t)

/-- An orbit in the site variables, read in the site and frozen variables. -/
def liftSite (gs : Orbit n d k) (m' : ℕ) : Orbit (n + m') d k where
  X x := gs.X (keptPart x)
  Z x := gs.Z (keptPart x)
  aff j := (gs.aff j).substitute (φ := keptPart)
    (fun i => FourTerm.Affine.coord (Fin.castAdd m' i))
  quad j := (gs.quad j).substitute (φ := keptPart)
    (fun i => FourTerm.Affine.coord (Fin.castAdd m' i))

/-- The middle piece of the reassembled product as an orbit in the site and
the frozen variables. -/
def middleOrbit (G : Law d k) (gs : Orbit n d k) (q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ) :
    Orbit (n + m') d k :=
  DH.product G (liftSite gs m')
    (stackOrbit q K₀ (fun x : Pt (n + m') => frozenPart x)
      (fun t => FourTerm.Affine.coord (Fin.natAdd n t))
      (Phase.middle_affine S (siteVec_coordinates ξ)))

variable {H₀ : AddSubgroup (Vec k)} {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}

lemma middleOrbit_at (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (i : Pt n) (z : Pt m') :
    DH.pointAt (middleOrbit F.G gs q K₀ S ξ) (Fin.append i z) =
      F.G.prod (DH.pointAt gs i)
        ((stackInsertion z q hi).J (Signal.Selection.inverse S (-siteVec ξ i))) := by
  have e1 : keptPart (Fin.append i z) = i := keptPart_append i z
  have e2 : frozenPart (Fin.append i z) = z := frozenPart_append i z
  show F.G.prod (gs.X (keptPart (Fin.append i z)),gs.Z (keptPart (Fin.append i z)))
      ((stackInsertion (frozenPart (Fin.append i z)) q hi).J
        (Signal.Selection.inverse S (-siteVec ξ (keptPart (Fin.append i z))))) = _
  rw [e1,e2]
  rfl

/-- The middle piece as one of Astra's factors in the site and the labels:
a label is a frozen coordinate of the point, and the base `c₀` of the block
in the frozen directions is subtracted inside. -/
theorem middle_factor (hi : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀) (gs : Orbit n d k)
    (S : DK.Frame (d + k * (m' + 1))) (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)
    (c₀ : Pt m') :
    ∃ Em : DS.Factor (n + m') d k, ∀ (i : Pt n) (lab : Pt m'),
      Em.eval (Fin.append (asReal i) (asReal lab)) =
        F.G.prod (DH.pointAt gs i)
          ((stackInsertion (lab - c₀) q hi).J
            (Signal.Selection.inverse S (-siteVec ξ i))) := by
  obtain ⟨Em,he⟩ := DH.to_factor
    (transOrbit (middleOrbit F.G gs q K₀ S ξ) (Fin.append (0 : Pt n) (-c₀)))
  refine ⟨Em,fun i lab => ?_⟩
  have e1 : Fin.append i lab + Fin.append (0 : Pt n) (-c₀) = Fin.append i (lab - c₀) := by
    funext t
    cases t using Fin.addCases with
    | left a => simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
    | right a =>
      simp only [Pi.add_apply,Fin.append_right,Pi.neg_apply,sub_eq_add_neg]
  rw [asReal_append,he]
  show DH.pointAt (middleOrbit F.G gs q K₀ S ξ)
    (Fin.append i lab + Fin.append (0 : Pt n) (-c₀)) = _
  rw [e1]
  exact middleOrbit_at hi gs S ξ i (lab - c₀)

/-- The site of a point of the block, read off its kept indices and frozen
offsets along the translated window path, is the site of the point. -/
lemma window_site (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) (Φ : AffSite n N)
    {y : Pt N} (hy : y ∈ V.support) :
    site (windowPath ((Φ.perm σ).shift (Fin.append 0 (Groups.tail (restrict V σ)).base))
        (Groups.head (restrict V σ)))
      (Fin.append (keptIndex V σ y) (frozenOffset V σ y)) = Φ.eval y := by
  rw [site_windowPath,AffSite.eval_shift,AffSite.eval_perm,decode V σ hy]
  congr 1
  funext t
  show y (σ (σ.symm t)) = y t
  rw [Equiv.apply_symm_apply]

/-- On the support the frozen offsets are the frozen coordinates of the
point minus the base. -/
lemma frozenOffset_eq (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {y : Pt N}
    (hy : y ∈ V.support) :
    frozenOffset V σ y =
      (fun t => y (σ (Fin.natAdd m t))) - (fun t => V.base (σ (Fin.natAdd m t))) := by
  obtain ⟨-,hp⟩ := idx_spec V hy
  funext t
  have hi : V.base (σ (Fin.natAdd m t)) + V.step * idx V y (σ (Fin.natAdd m t)) =
      y (σ (Fin.natAdd m t)) := congrFun hp _
  show (V.step:ℤ) * idx V y (σ (Fin.natAdd m t)) =
    y (σ (Fin.natAdd m t)) - V.base (σ (Fin.natAdd m t))
  linarith

variable {L : ℝ} {gs : Orbit n d k}

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N} {b : ℝ} (D₀ : DJ.Expansion F (b^2)) (a₁ : Pt n → ℝ)
  (T₀ : DH.Top F (Signal.hidden D₀ V.support (fun y => a₁ (Φ.eval y)) g.X g.Z)
    (Groups.head (restrict V σ)).box L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)
  (S : DK.Frame (d + k * (m' + 1)))
  (ξ : Fin (d + k * (m' + 1)) → Fin n → ℝ)

/-- The middle piece of the reassembled product of a window is the middle
orbit at the site and the frozen offsets of the point. -/
theorem window_middle {y : Pt N} (hy : y ∈ V.support) :
    F.G.prod ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).g y)
        (((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
            hdim).direction y).J
          (Signal.Selection.inverse S (-agreeY Φ ξ y))) =
      DH.pointAt (middleOrbit F.G gs q K₀ S ξ)
        (Fin.append (Φ.eval y) (frozenOffset V σ y)) := by
  rw [middleOrbit_at (topShift T₀).iso gs S ξ (Φ.eval y) (frozenOffset V σ y)]
  show F.G.prod
      (DH.pointAt gs (site (windowPath
          ((Φ.perm σ).shift (Fin.append 0 (Groups.tail (restrict V σ)).base))
          (Groups.head (restrict V σ)))
        (Fin.append (keptIndex V σ y) (frozenOffset V σ y))))
      ((stackInsertion (frozenOffset V σ y) q (topShift T₀).iso).J
        (Signal.Selection.inverse S (-agreeY Φ ξ y))) = _
  rw [window_site σ V Φ hy]
  rfl

/-- One factor in the site and the labels gives the middle piece at every
point of the block: it is evaluated at the site of the point and at its
frozen coordinates. -/
theorem window_middle_factor :
    ∃ Em : DS.Factor (n + m') d k, ∀ y ∈ V.support,
      F.G.prod
          ((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1 hdim).g y)
          (((windowCoords σ V T₀ hb hf hl hk (fun _ => le_rfl) hz hL hLz hL1
              hdim).direction y).J
            (Signal.Selection.inverse S (-agreeY Φ ξ y))) =
        Em.eval (Fin.append (asReal (Φ.eval y))
          (asReal (fun t => y (σ (Fin.natAdd m t))))) := by
  obtain ⟨Em,he⟩ := middle_factor (topShift T₀).iso gs S ξ
    (fun t => V.base (σ (Fin.natAdd m t)))
  refine ⟨Em,fun y hy => ?_⟩
  rw [he,← frozenOffset_eq σ V hy,
    ← middleOrbit_at (topShift T₀).iso gs S ξ (Φ.eval y) (frozenOffset V σ y)]
  exact window_middle σ V D₀ a₁ T₀ hb hf hl hk hz hL hLz hL1 hdim S ξ hy

end window

end DX
end FourTerm
