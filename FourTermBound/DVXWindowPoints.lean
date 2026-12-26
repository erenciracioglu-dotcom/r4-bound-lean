module

public import FourTermBound.DVXStackCoords
public import FourTermBound.DVReindex
public import FourTermBound.DVSliceGroups

@[expose] public section

/-!
# The stacked coordinates on the points of a progression

Written by Claude (step C5 for `SampleContacts`; DS section 3, formula (5)
on the whole block). `stack_realize` is stated for points given by a kept
index and a frozen value. Here a point `y` of a progression `V` in `N`
variables, with the kept variables brought to the front by a renaming `σ`,
is named by its indices in the kept variables (`keptIndex`) and by its
frozen variables measured from the base of the progression
(`frozenOffset`), so that the frozen values are at most step times length.
For this the orbit and the site map are translated by the base of the
frozen variables (`transOrbit`, `AffSite.shift`), and a `Top` structure at
that base becomes one at zero (`topShift`). `window_realize` is formula (5)
at every point of the support of `V`.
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

variable {n m m' d k N : ℕ} {H₀ : AddSubgroup (Vec k)}

lemma append_shift (a : Pt m) (b : Pt m') :
    Fin.append a (0 : Pt m') + Fin.append (0 : Pt m) b = Fin.append a b := by
  funext i
  cases i using Fin.addCases with
  | left t => simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero]
  | right t => simp only [Pi.add_apply,Fin.append_right,Pi.zero_apply,zero_add]

lemma shift_affine (c : Pt N) (i : Fin N) :
    FourTerm.Affine (fun x : Pt N => (((x + c) i : ℤ) : ℝ)) := by
  have h := (Affine.coord (n:=N) i).add (Affine.const (n:=N) ((c i : ℤ) : ℝ))
  have e : (fun x : Pt N => (((x + c) i : ℤ) : ℝ)) =
      fun x => ((x i : ℤ) : ℝ) + ((c i : ℤ) : ℝ) := by
    funext x
    simp only [Pi.add_apply,Int.cast_add]
  rw [e]
  exact h

/-- An orbit translated in its variables. -/
def transOrbit (g : Orbit N d k) (c : Pt N) : Orbit N d k where
  X x := g.X (x + c)
  Z x := g.Z (x + c)
  aff j := (g.aff j).substitute (shift_affine c)
  quad j := (g.quad j).substitute (shift_affine c)

/-- An affine site map translated in its variables. -/
def AffSite.shift (Φ : AffSite n N) (c : Pt N) : AffSite n N := ⟨Φ.eval c,Φ.col⟩

lemma AffSite.eval_shift (Φ : AffSite n N) (c z : Pt N) :
    (Φ.shift c).eval z = Φ.eval (z + c) := by
  funext i
  show Φ.base i + ∑ t, Φ.col i t * c t + ∑ t, Φ.col i t * z t =
    Φ.base i + ∑ t, Φ.col i t * (z + c) t
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

lemma keepOrbit_shift (g : Orbit (m + m') d k) (W : Progressions m) (w₀ : Pt m') :
    keepOrbit (transOrbit g (Fin.append 0 w₀)) W 0 = keepOrbit g W w₀ := by
  apply orbit_ext
  · funext y
    show g.X (Fin.append (W.point y) 0 + Fin.append 0 w₀) = g.X (Fin.append (W.point y) w₀)
    rw [append_shift]
  · funext y
    show g.Z (Fin.append (W.point y) 0 + Fin.append 0 w₀) = g.Z (Fin.append (W.point y) w₀)
    rw [append_shift]

lemma keepPath_shift (Φ : AffSite n (m + m')) (W : Progressions m) (w₀ : Pt m') :
    keepPath (Φ.shift (Fin.append 0 w₀)) W 0 = keepPath Φ W w₀ := by
  show ((fun i j => (W.step:ℤ) * Φ.col i (Fin.castAdd m' j)),
      (Φ.shift (Fin.append 0 w₀)).eval (Fin.append W.base 0)) =
    ((fun i j => (W.step:ℤ) * Φ.col i (Fin.castAdd m' j)),
      Φ.eval (Fin.append W.base w₀))
  rw [AffSite.eval_shift,append_shift]

/-- The index of a point of a progression. -/
def idx (V : Progressions N) (y : Pt N) : Pt N := Function.invFun V.point y

lemma idx_point (V : Progressions N) (u : Pt N) : idx V (V.point u) = u :=
  Function.leftInverse_invFun V.inj_point u

lemma idx_spec (V : Progressions N) {y : Pt N} (hy : y ∈ V.support) :
    idx V y ∈ V.box.sites ∧ V.point (idx V y) = y := by
  rw [← V.image_point] at hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  rw [idx_point]
  exact ⟨hu,rfl⟩

/-- The indices of a point in the kept variables. -/
def keptIndex (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) : Pt m :=
  fun j => idx V y (σ (Fin.castAdd m' j))

/-- The frozen variables of a point, measured from the base. -/
def frozenOffset (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) (y : Pt N) : Pt m' :=
  fun t => (V.step:ℤ) * idx V y (σ (Fin.natAdd m t))

lemma decode (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {y : Pt N}
    (hy : y ∈ V.support) :
    Fin.append ((Groups.head (restrict V σ)).point (keptIndex V σ y)) (frozenOffset V σ y) +
      Fin.append (0 : Pt m) (Groups.tail (restrict V σ)).base = y ∘ σ := by
  obtain ⟨-,hp⟩ := idx_spec V hy
  funext i
  have hi : V.base (σ i) + V.step * idx V y (σ i) = y (σ i) := congrFun hp (σ i)
  cases i using Fin.addCases with
  | left j =>
    simp only [Pi.add_apply,Fin.append_left,Pi.zero_apply,add_zero,Function.comp_apply]
    exact hi
  | right t =>
    simp only [Pi.add_apply,Fin.append_right,Function.comp_apply]
    rw [← hi]
    show (V.step:ℤ) * idx V y (σ (Fin.natAdd m t)) + V.base (σ (Fin.natAdd m t)) = _
    ring

lemma point_decode (g : Orbit N d k) (V : Progressions N) (σ : Fin (m + m') ≃ Fin N)
    {y : Pt N} (hy : y ∈ V.support) :
    DH.pointAt g y =
      DH.pointAt (transOrbit (permOrbit g σ)
          (Fin.append 0 (Groups.tail (restrict V σ)).base))
        (Fin.append ((Groups.head (restrict V σ)).point (keptIndex V σ y))
          (frozenOffset V σ y)) := by
  have e := decode V σ hy
  have e2 : (y ∘ σ) ∘ σ.symm = y := by
    funext t
    show y (σ (σ.symm t)) = y t
    rw [Equiv.apply_symm_apply]
  show (g.X y,g.Z y) =
    (g.X ((Fin.append ((Groups.head (restrict V σ)).point (keptIndex V σ y))
        (frozenOffset V σ y) + Fin.append (0 : Pt m) (Groups.tail (restrict V σ)).base) ∘
          σ.symm),
      g.Z ((Fin.append ((Groups.head (restrict V σ)).point (keptIndex V σ y))
        (frozenOffset V σ y) + Fin.append (0 : Pt m) (Groups.tail (restrict V σ)).base) ∘
          σ.symm))
  rw [e,e2]

lemma keptIndex_mem (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {y : Pt N}
    (hy : y ∈ V.support) (Hs : Fin m → ℕ) (hs : ∀ j, 0 < Hs j)
    (hlen : ∀ j, V.len (σ (Fin.castAdd m' j)) ≤ Hs j) :
    keptIndex V σ y ∈ (⟨m,Hs,hs⟩ : Box).sites := by
  obtain ⟨hu,-⟩ := idx_spec V hy
  have h := (Box.mem V.box (idx V y)).mp hu
  rw [Box.mem (⟨m,Hs,hs⟩ : Box)]
  exact fun j => ⟨(h _).1,(h _).2.trans_le (by exact_mod_cast hlen j)⟩

lemma frozenOffset_bound (V : Progressions N) (σ : Fin (m + m') ≃ Fin N) {y : Pt N}
    (hy : y ∈ V.support) :
    1 + ∑ t, |(frozenOffset V σ y t : ℝ)| ≤
      1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) := by
  obtain ⟨hu,-⟩ := idx_spec V hy
  have h := (Box.mem V.box (idx V y)).mp hu
  refine add_le_add le_rfl (Finset.sum_le_sum fun t _ => ?_)
  have h1 := (h (σ (Fin.natAdd m t))).1
  have h2 := (h (σ (Fin.natAdd m t))).2
  have h1' : (0:ℝ) ≤ (idx V y (σ (Fin.natAdd m t)) : ℝ) := by exact_mod_cast h1
  have h2' : (idx V y (σ (Fin.natAdd m t)) : ℝ) ≤ V.len (σ (Fin.natAdd m t)) := by
    exact_mod_cast h2.le
  show |(((V.step:ℤ) * idx V y (σ (Fin.natAdd m t)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_mul,Int.cast_natCast,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h1')]
  exact mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _)

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}
  {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}

/-- A `Top` structure at a frozen value `w₀` is one at frozen value zero
for the translated orbit and site map. -/
def topShift {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}
    {w₀ : Pt m'}
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W w₀) (keepOrbit g W w₀)) :
    DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q
      (keepPath (Φ.shift (Fin.append 0 w₀)) W 0)
      (keepOrbit (transOrbit g (Fin.append 0 w₀)) W 0) := by
  rw [keepPath_shift,keepOrbit_shift]
  exact T₀

section window
variable (σ : Fin (m + m') ≃ Fin N) (V : Progressions N) {g : Orbit N d k}
  {Φ : AffSite n N}
  (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q
    (keepPath (Φ.perm σ) (Groups.head (restrict V σ)) (Groups.tail (restrict V σ)).base)
    (keepOrbit (permOrbit g σ) (Groups.head (restrict V σ))
      (Groups.tail (restrict V σ)).base))
  {b Bd Lz : ℝ} (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
  (hlen : ∀ j, V.len (σ (Fin.castAdd m' j)) ≤ Hs j)
  (hz : 1 + ∑ t : Fin m', (V.step:ℝ) * V.len (σ (Fin.natAdd m t)) ≤ exp Lz)
  (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
  (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd)

/-- The stacked coordinates on the support of a progression. -/
def windowCoords :
    Signal.Coordinates F H₀ V.support b Bd (exp (-b)) (d + k * (m' + 1)) :=
  stackCoords (topShift T₀) (keptIndex V σ) (frozenOffset V σ) V.support hb hf hl hk
    (fun _ hy => keptIndex_mem V σ hy Hs hs hlen)
    (fun _ hy => (frozenOffset_bound V σ hy).trans hz) hL hLz hL1 hdim

/-- The stacked variable at a point of a progression. -/
def windowVar (y : Pt N) : Vec (d + k * (m' + 1)) :=
  topVar (topShift T₀) (keptIndex V σ y) (frozenOffset V σ y)

/-- DS (5) on the whole block: at every point of the support the orbit of
the sample has the class of the formula of the stacked coordinates at the
stacked variable. -/
theorem window_realize (h₀ : gs.X 0 = 0) {y : Pt N} (hy : y ∈ V.support) :
    Signal.equivalent F H₀ (DH.pointAt g y)
      ((windowCoords σ V T₀ hb hf hl hk hlen hz hL hLz hL1 hdim).test.formula y
        (windowVar σ V T₀ y)) := by
  have h := stack_realize (topShift T₀) (keptIndex V σ) (frozenOffset V σ) V.support
    hb hf hl hk (fun _ hy => keptIndex_mem V σ hy Hs hs hlen)
    (fun _ hy => (frozenOffset_bound V σ hy).trans hz) hL hLz hL1 hdim h₀ y
  rw [← point_decode g V σ hy] at h
  exact h

end window

end DX
end FourTerm
