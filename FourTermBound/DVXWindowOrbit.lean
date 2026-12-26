module

public import FourTermBound.DVXTwoRecover
public import FourTermBound.DVXWindowMatch
public import FourTermBound.DVFastTerm
public import FourTermBound.DVDHPrincipal

@[expose] public section

/-!
# The orbit of a sample on a window against the fixed orbit, in kept and frozen variables

Written by Claude (step C5 for `SampleContacts`; DS section 3, formula (5)
before the rounding of the horizontal constant and before the stacking).
Astra's structure `DH.Top` on the box of the kept variables, at the frozen
value zero, relates the principal part of the orbit of a sample to a
bounded left factor `e`, the fast part of the fixed orbit `gs` along the
path, and a rational right factor `r₀`. The slopes of the path and the
principal part do not depend on the frozen value, so the same `e`, `r₀` and
`θ` serve every frozen value. Here the composed orbit
`e (v) * gs (site (v, z)) * K₀ (θ v) * r₀ (v)` is written as one orbit in
the kept index `v` and the frozen value `z` (`windowComposed`), and
`recover_two` gives: at every point of the window the orbit of the sample
is, modulo the hidden subgroup, this composed orbit multiplied on the left
by a horizontal term that depends only on `z` and corrected by the central
term `twoLower` (`top_window`).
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

variable {n m m' d k : ℕ} {H₀ : AddSubgroup (Vec k)}

/-- Two orbits with the same horizontal and central functions are equal. -/
lemma orbit_ext {g h : Orbit n d k} (hX : g.X = h.X) (hZ : g.Z = h.Z) : g = h := by
  obtain ⟨X,Z,_,_⟩ := g
  obtain ⟨X',Z',_,_⟩ := h
  have h1 : X = X' := hX
  have h2 : Z = Z' := hZ
  subst h1
  subst h2
  rfl

/-- An orbit in the kept variables, read as an orbit in kept and frozen
variables. -/
def liftKept (e : Orbit m d k) : Orbit (m + m') d k where
  X x := e.X (fun t => x (Fin.castAdd m' t))
  Z x := e.Z (fun t => x (Fin.castAdd m' t))
  aff j := (e.aff j).substitute (fun t => Affine.coord (Fin.castAdd m' t))
  quad j := (e.quad j).substitute (fun t => Affine.coord (Fin.castAdd m' t))

lemma slice_liftKept (e : Orbit m d k) (z : Pt m') : slice (liftKept e) z = e := by
  apply orbit_ext
  · funext y
    show e.X (fun t => Fin.append y z (Fin.castAdd m' t)) = e.X y
    simp only [Fin.append_left]
  · funext y
    show e.Z (fun t => Fin.append y z (Fin.castAdd m' t)) = e.Z y
    simp only [Fin.append_left]

lemma index_affine (W : Progressions m) (i : Fin (m + m')) :
    FourTerm.Affine (fun x : Pt (m + m') =>
      ((Fin.append (W.point (fun t => x (Fin.castAdd m' t)))
        (fun t => x (Fin.natAdd m t)) i : ℤ) : ℝ)) := by
  cases i using Fin.addCases with
  | left t => simpa only [Fin.append_left] using
      (W.affine t).substitute (fun s => Affine.coord (Fin.castAdd m' s))
  | right t => simpa only [Fin.append_right] using Affine.coord (Fin.natAdd m t)

/-- The orbit of a window in the index of the kept variables and the value
of the frozen ones. -/
def indexOrbit (g : Orbit (m + m') d k) (W : Progressions m) : Orbit (m + m') d k where
  X x := g.X (Fin.append (W.point (fun t => x (Fin.castAdd m' t)))
    (fun t => x (Fin.natAdd m t)))
  Z x := g.Z (Fin.append (W.point (fun t => x (Fin.castAdd m' t)))
    (fun t => x (Fin.natAdd m t)))
  aff j := (g.aff j).substitute (index_affine W)
  quad j := (g.quad j).substitute (index_affine W)

lemma index_at (g : Orbit (m + m') d k) (W : Progressions m) (y : Pt m) (z : Pt m') :
    DH.pointAt (indexOrbit g W) (Fin.append y z) =
      DH.pointAt g (Fin.append (W.point y) z) := by
  show (g.X (Fin.append (W.point (fun t => Fin.append y z (Fin.castAdd m' t)))
      (fun t => Fin.append y z (Fin.natAdd m t))),
    g.Z (Fin.append (W.point (fun t => Fin.append y z (Fin.castAdd m' t)))
      (fun t => Fin.append y z (Fin.natAdd m t)))) = _
  simp only [Fin.append_left,Fin.append_right]
  rfl

lemma slice_index (g : Orbit (m + m') d k) (W : Progressions m) (z : Pt m') :
    slice (indexOrbit g W) z = keepOrbit g W z := by
  apply orbit_ext
  · funext y
    exact congrArg Prod.fst (index_at g W y z)
  · funext y
    exact congrArg Prod.snd (index_at g W y z)

/-- The path of an affine map in the index of the kept variables and the
value of the frozen ones. -/
def windowPath (Φ : AffSite n (m + m')) (W : Progressions m) :
    DI.Sample.Path n (m + m') :=
  (fun i => Fin.append (fun j => (W.step:ℤ) * Φ.col i (Fin.castAdd m' j))
    (fun j => Φ.col i (Fin.natAdd m j)),Φ.eval (Fin.append W.base 0))

lemma site_windowPath (Φ : AffSite n (m + m')) (W : Progressions m) (y : Pt m)
    (z : Pt m') :
    site (windowPath Φ W) (Fin.append y z) = Φ.eval (Fin.append (W.point y) z) := by
  funext i
  have e1 : Φ.eval (Fin.append (W.point y) z) i =
      Φ.base i + ∑ t : Fin (m + m'), Φ.col i t * (Fin.append (W.point y) z) t := rfl
  have e2 : Φ.eval (Fin.append W.base (0 : Pt m')) i =
      Φ.base i + ∑ t : Fin (m + m'), Φ.col i t * (Fin.append W.base (0 : Pt m')) t := rfl
  have e3 : site (windowPath Φ W) (Fin.append y z) i =
      Φ.eval (Fin.append W.base (0 : Pt m')) i +
        ∑ t : Fin (m + m'), (Fin.append y z) t *
          (Fin.append (fun j => (W.step:ℤ) * Φ.col i (Fin.castAdd m' j))
            (fun j => Φ.col i (Fin.natAdd m j)) t) := rfl
  rw [e3,e1,e2,Fin.sum_univ_add,Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Progressions.point,Pi.zero_apply,
    mul_zero,Finset.sum_const_zero,add_zero]
  have e4 : ∑ j : Fin m, Φ.col i (Fin.castAdd m' j) *
        (W.base j + (W.step:ℤ) * y j) =
      ∑ j : Fin m, Φ.col i (Fin.castAdd m' j) * W.base j +
        ∑ j, y j * ((W.step:ℤ) * Φ.col i (Fin.castAdd m' j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ j : Fin m', Φ.col i (Fin.natAdd m j) * z j =
      ∑ j : Fin m', z j * Φ.col i (Fin.natAdd m j) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e4,e5]
  ring

lemma slice_pull (gs : Orbit n d k) (Φ : AffSite n (m + m')) (W : Progressions m)
    (z : Pt m') :
    slice (DH.pull gs (windowPath Φ W)) z = DH.pull gs (keepPath Φ W z) := by
  have hk (y : Pt m) : site (windowPath Φ W) (Fin.append y z) =
      site (keepPath Φ W z) y := by
    rw [site_windowPath,site_keepPath]
  apply orbit_ext
  · funext y
    show gs.X (site (windowPath Φ W) (Fin.append y z)) = gs.X (site (keepPath Φ W z) y)
    rw [hk]
  · funext y
    show gs.Z (site (windowPath Φ W) (Fin.append y z)) = gs.Z (site (keepPath Φ W z) y)
    rw [hk]

lemma lift_coords {θ : Pt m → Vec d} (a : Phase.Coordinates θ) :
    Phase.Coordinates (fun x : Pt (m + m') => θ (fun t => x (Fin.castAdd m' t))) :=
  fun i => (a i).substitute (fun t => Affine.coord (Fin.castAdd m' t))

lemma slice_horizontal (K₀ : Vec d →ₗ[ℝ] Vec d) {θ : Pt m → Vec d}
    (a : Phase.Coordinates θ) (z : Pt m') :
    slice (DH.horizontal K₀ (lift_coords (m':=m') a) k) z = DH.horizontal K₀ a k := by
  apply orbit_ext
  · funext y
    show K₀ (θ (fun t => Fin.append y z (Fin.castAdd m' t))) = K₀ (θ y)
    simp only [Fin.append_left]
  · rfl

/-- The composed orbit `e * gs (site) * K₀ θ * r₀` in the index of the kept
variables and the value of the frozen ones. -/
def windowComposed (G : Law d k) (e r₀ : Orbit m d k) (gs : Orbit n d k)
    (Φ : AffSite n (m + m')) (W : Progressions m) (K₀ : Vec d →ₗ[ℝ] Vec d)
    {θ : Pt m → Vec d} (a : Phase.Coordinates θ) : Orbit (m + m') d k :=
  DH.composed G (liftKept e) gs (windowPath Φ W) K₀ (lift_coords (m':=m') a) (liftKept r₀)

lemma slice_composed (G : Law d k) (e r₀ : Orbit m d k) (gs : Orbit n d k)
    (Φ : AffSite n (m + m')) (W : Progressions m) (K₀ : Vec d →ₗ[ℝ] Vec d)
    {θ : Pt m → Vec d} (a : Phase.Coordinates θ) (z : Pt m') :
    slice (windowComposed G e r₀ gs Φ W K₀ a) z =
      DH.composed G e gs (keepPath Φ W z) K₀ a r₀ := by
  have h1 : slice (windowComposed G e r₀ gs Φ W K₀ a) z =
      DH.product G (slice (liftKept e) z)
        (DH.product G (slice (DH.pull gs (windowPath Φ W)) z)
          (DH.product G (slice (DH.horizontal K₀ (lift_coords (m':=m') a) k) z)
            (slice (liftKept r₀) z))) := rfl
  rw [h1,slice_liftKept,slice_liftKept,slice_pull,slice_horizontal]
  rfl

/-- DS (5) before rounding and stacking: at every point of the window the
orbit is, modulo the hidden subgroup, the composed orbit multiplied on the
left by the horizontal gap and corrected by the central term `twoLower`. -/
theorem top_window {F : Test d k} (Φ : AffSite n (m + m')) (W : Progressions m)
    (g : Orbit (m + m') d k) (gs : Orbit n d k) {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ}
    {L : ℝ} (Hs : Fin m → ℕ) (hs : ∀ j, 0 < Hs j)
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (h₀ : gs.X 0 = 0) (v : Pt m) (z : Pt m') :
    Signal.ModCenter H₀ (DH.pointAt g (Fin.append (W.point v) z))
      (DH.bump (DH.pointAt (DH.product F.G
          (gapOrbit (indexOrbit g W) (windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine))
          (windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine)) (Fin.append v z))
        (twoLower F.G (indexOrbit g W)
          (windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine) v z)) := by
  have hq : ∀ z' y, Signal.ModCenter H₀ (DH.principal (slice (indexOrbit g W) z') y)
      (DH.principal (slice (windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine) z') y) := by
    intro z' y
    rw [slice_index,slice_composed]
    apply DH.principal.composed T₀.affine h₀ T₀.commute
    intro y'
    rw [principal_frozen g W z' 0 y']
    exact T₀.relation y'
  have hr := recover_two F.G (indexOrbit g W)
    (windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine) hq v z
  rw [index_at] at hr
  exact hr

end DX
end FourTerm
