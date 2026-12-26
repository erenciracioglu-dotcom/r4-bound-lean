module

public import FourTermBound.DVXStackInsert
public import FourTermBound.DVDHRealize

@[expose] public section

/-!
# Coordinates with the stacked inserted map on the points of a window

Written by Claude (step C5 for `SampleContacts`; DS section 3, formula (5)
and the sentence "D is a real matrix of slopes"). `stackCoords` is Astra's
structure `Signal.Coordinates` on a finite set of points, each given by its
index `vOf i` in the kept variables and its value `zOf i` of the frozen
ones: left factor `topLeft`, the fixed orbit at the site of the point, the
stacked inserted map at `zOf i`, and the rational right factor of the `Top`
structure. `stack_realize` says that the orbit of the sample at each point
has the class of the formula of these coordinates at the stacked variable
`topVar`, and `stackVar_affine` that the stacked variable is its value at
kept index zero plus a sum of the kept indices times slopes that do not
depend on the frozen variables.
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

variable {n m m' d k : ℕ} {H₀ : AddSubgroup (Vec k)} {β : Type}

lemma exp_two_le {a c Bd : ℝ} (ha : a + 1 ≤ Bd) (hc : c + 1 ≤ Bd) :
    exp a + exp c ≤ exp Bd := by
  have e1 : exp Bd = exp (Bd-1) * exp 1 := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : (2:ℝ) ≤ exp 1 := by
    have h := Real.add_one_le_exp (1:ℝ)
    linarith only [h]
  have a1 : exp a ≤ exp (Bd-1) := exp_le_exp.mpr (by linarith only [ha])
  have a2 : exp c ≤ exp (Bd-1) := exp_le_exp.mpr (by linarith only [hc])
  have a3 : 2 * exp (Bd-1) ≤ exp (Bd-1) * exp 1 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left e2 (exp_pos _).le
  linarith only [a1,a2,a3,e1]

/-- The slope of the stacked variable in the kept variable `j`. -/
def stackSlope (G : Law d k) (g₁ h : Orbit (m + m') d k) (q : ℕ) (θ : Pt m → Vec d)
    (j : Fin m) : Vec (d + k * (m' + 1)) :=
  stackOf ((q:ℝ)⁻¹ • (θ (axis j) - θ 0))
    (Fin.cons (baseSlope G g₁ h j) (fun t => crossSlope G g₁ h j t))

/-- The stacked variable is affine in the kept variables, with slopes that
do not depend on the frozen variables. -/
theorem stackVar_affine (G : Law d k) (g₁ h : Orbit (m + m') d k) (q : ℕ)
    {θ : Pt m → Vec d} (hθ : Phase.Coordinates θ) (v : Pt m) (z : Pt m') :
    stackVar G g₁ h q θ v z = stackVar G g₁ h q θ 0 z +
      ∑ j, (v j : ℝ) • stackSlope G g₁ h q θ j := by
  funext x
  simp only [stackVar,stackSlope,stackOf,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  cases x using Fin.addCases with
  | left a =>
    simp only [Fin.append_left,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    rw [affine_expand (hθ a) v,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  | right c =>
    simp only [Fin.append_right]
    generalize (finProdFinEquiv.symm c).2 = t
    generalize (finProdFinEquiv.symm c).1 = i
    refine Fin.cases ?_ (fun t' => ?_) t
    · simp only [Fin.cons_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    · simp only [Fin.cons_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}
  {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}
  {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}

/-- The coordinates of DS section 3 on a finite set of points of a window,
each given by its kept index and its frozen value. -/
def stackCoords
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (vOf : β → Pt m) (zOf : β → Pt m') (s : Finset β) {b Bd Lz : ℝ}
    (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hv : ∀ i ∈ s, vOf i ∈ (⟨m,Hs,hs⟩ : Box).sites)
    (hz : ∀ i ∈ s, 1 + ∑ t, |(zOf i t : ℝ)| ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd) :
    Signal.Coordinates F H₀ s b Bd (exp (-b)) (d + k * (m' + 1)) where
  big := hb
  high := by linarith only [hb,hl,hL1]
  floor := by
    rw [exp_le_exp]
    linarith only [hb,hl,hL1]
  dim := hdim
  data := hf
  q := q
  positive := T₀.positive
  e i := topLeft T₀ (vOf i) (zOf i)
  g i := DH.pointAt gs (site (windowPath Φ W) (Fin.append (vOf i) (zOf i)))
  U i := T₀.rat.U (vOf i)
  V i := T₀.rat.V (vOf i)
  direction i := stackInsertion (zOf i) q T₀.iso
  small i hi := by
    intro j
    have h1 := rounded_gap_bound F.G (indexOrbit g W) (topComposed T₀) (vOf i) (zOf i) j
    have h2 := (T₀.small (vOf i) (hv i hi)).1 j
    show |(gapOrbit (topRounded T₀) (topComposed T₀)).X (Fin.append (vOf i) (zOf i)) j +
      T₀.e.X (vOf i) j| ≤ exp Bd
    exact (abs_add_le _ _).trans
      ((add_le_add (h1.trans (hz i hi)) h2).trans (exp_two_le hLz hL1))
  size i hi := stack_size hk (by linarith only [hb,hl]) T₀.denom le_rfl (zOf i)
    (hz i hi) hL T₀.iso
  periods i _ := stack_integral hk (zOf i) T₀.iso
  commute i _ := stack_compatible (zOf i) T₀.iso _ (fun u => T₀.commute u _)

/-- DS (5) in Astra's coordinates: at every point the orbit of the sample
has the class of the formula of the stacked coordinates at the stacked
variable. -/
theorem stack_realize
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (vOf : β → Pt m) (zOf : β → Pt m') (s : Finset β) {b Bd Lz : ℝ}
    (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hk : DH.Param K₀ L)
    (hv : ∀ i ∈ s, vOf i ∈ (⟨m,Hs,hs⟩ : Box).sites)
    (hz : ∀ i ∈ s, 1 + ∑ t, |(zOf i t : ℝ)| ≤ exp Lz)
    (hL : 2*L + Lz ≤ Bd) (hLz : Lz + 1 ≤ Bd) (hL1 : L + 1 ≤ Bd)
    (hdim : ((d + k * (m' + 1) : ℕ) : ℝ) ≤ 12*Bd) (h₀ : gs.X 0 = 0) (i : β) :
    Signal.equivalent F H₀ (DH.pointAt g (Fin.append (W.point (vOf i)) (zOf i)))
      ((stackCoords T₀ vOf zOf s hb hf hl hk hv hz hL hLz hL1 hdim).test.formula i
        (topVar T₀ (vOf i) (zOf i))) := by
  have h := top_window_formula T₀ h₀ (vOf i) (zOf i)
  rw [T₀.rat.eval] at h
  exact h

/-- The stacked variable of the window is affine in the kept index, with
slopes that do not depend on the frozen variables. -/
theorem topVar_affine
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (v : Pt m) (z : Pt m') :
    topVar T₀ v z = topVar T₀ 0 z +
      ∑ j, (v j : ℝ) • stackSlope F.G (topRounded T₀) (topComposed T₀) q T₀.θ j :=
  stackVar_affine F.G (topRounded T₀) (topComposed T₀) q T₀.affine v z

end DX
end FourTerm
