module

public import FourTermBound.DVXWindowOrbit
public import FourTermBound.DVXTwoStack

@[expose] public section

/-!
# Rounding the horizontal gap of a window to an integer affine polynomial

Written by Claude (step C5 for `SampleContacts`; DS section 3: "Round the
coefficients of that affine form to integers and use the resulting integer
affine horizontal polynomial as gamma(z), with central coordinate zero. Put
the bounded remainder in e_0"). In `recover_two` the horizontal gap between
the two orbits is affine in the frozen variables `z` and can be large. Here
the integer parts of its coefficients form an integer affine polynomial
`gapRound`; multiplying the first orbit on the right by minus this lattice
polynomial does not change its class (`round_equivalent`), keeps the
principal parts in the kept variables, and leaves a horizontal gap of size
at most `1 + sum |z t|` (`rounded_gap_bound`). `top_window_round` is the
statement for the orbit of a sample on a window against the fixed orbit.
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

/-- The horizontal gap between two orbits at kept variables zero. -/
def gapAt (g h : Orbit (m + m') d k) (z : Pt m') : Vec d :=
  g.X (Fin.append 0 z) - h.X (Fin.append 0 z)

lemma gapAt_affine (g h : Orbit (m + m') d k) (i : Fin d) :
    FourTerm.Affine (fun z : Pt m' => gapAt g h z i) :=
  ((g.aff i).substitute (frozen_affine (0 : Pt m))).sub
    ((h.aff i).substitute (frozen_affine (0 : Pt m)))

/-- The integer affine polynomial whose coefficients are the integer parts
of the coefficients of the horizontal gap. -/
def gapRound (g h : Orbit (m + m') d k) (z : Pt m') : Pt d :=
  fun i => ⌊gapAt g h 0 i⌋ + ∑ t, z t * ⌊gapAt g h (axis t) i - gapAt g h 0 i⌋

lemma gap_fract (g h : Orbit (m + m') d k) (z : Pt m') (i : Fin d) :
    gapAt g h z i - (gapRound g h z i : ℝ) =
      Int.fract (gapAt g h 0 i) +
        ∑ t, (z t : ℝ) * Int.fract (gapAt g h (axis t) i - gapAt g h 0 i) := by
  have h1 := affine_expand (gapAt_affine g h i) z
  have e : ∑ t, (z t : ℝ) * Int.fract (gapAt g h (axis t) i - gapAt g h 0 i) =
      ∑ t, (z t : ℝ) * (gapAt g h (axis t) i - gapAt g h 0 i) -
        ∑ t, (z t : ℝ) * (⌊gapAt g h (axis t) i - gapAt g h 0 i⌋ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      rw [Int.fract]
      ring
  have e2 : (gapRound g h z i : ℝ) = (⌊gapAt g h 0 i⌋ : ℝ) +
      ∑ t, (z t : ℝ) * (⌊gapAt g h (axis t) i - gapAt g h 0 i⌋ : ℝ) := by
    simp only [gapRound,Int.cast_add,Int.cast_sum,Int.cast_mul]
  have e3 : Int.fract (gapAt g h 0 i) = gapAt g h 0 i - (⌊gapAt g h 0 i⌋ : ℝ) := rfl
  rw [e,e2,e3]
  linarith only [h1]

lemma gap_round_bound (g h : Orbit (m + m') d k) (z : Pt m') (i : Fin d) :
    |gapAt g h z i - (gapRound g h z i : ℝ)| ≤ 1 + ∑ t, |(z t : ℝ)| := by
  rw [gap_fract]
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)))
  · rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · rw [abs_mul,abs_of_nonneg (Int.fract_nonneg (gapAt g h (axis t) i - gapAt g h 0 i))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

lemma round_affine (c₀ : ℤ) (c : Fin m' → ℤ) :
    FourTerm.Affine (fun x : Pt (m + m') =>
      ((-(c₀ + ∑ t, x (Fin.natAdd m t) * c t) : ℤ) : ℝ)) := by
  refine ⟨-(c₀:ℝ),Fin.append (fun _ : Fin m => (0:ℝ)) (fun t => -(c t:ℝ)),?_⟩
  funext x
  have e : ∑ t : Fin m', -(c t:ℝ) * (x (Fin.natAdd m t) : ℝ) =
      -∑ t : Fin m', (x (Fin.natAdd m t):ℝ) * (c t:ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [form,Fin.sum_univ_add,Fin.append_left,Fin.append_right,zero_mul,
    Finset.sum_const_zero,zero_add]
  rw [e]
  push_cast
  ring

/-- Minus the rounded gap, as a horizontal orbit with values in the
lattice that depends only on the frozen variables. -/
def roundOrbit (g h : Orbit (m + m') d k) : Orbit (m + m') d k where
  X x := asReal (-(gapRound g h (fun t => x (Fin.natAdd m t))))
  Z _ := asReal (0 : Pt k)
  aff j := by
    have h1 := round_affine (m:=m) ⌊gapAt g h 0 j⌋
      (fun t => ⌊gapAt g h (axis t) j - gapAt g h 0 j⌋)
    exact h1
  quad _ := Quadratic.const _

lemma round_at (g h : Orbit (m + m') d k) (v : Pt m) (z : Pt m') :
    DH.pointAt (roundOrbit g h) (Fin.append v z) =
      (asReal (-(gapRound g h z)),asReal (0 : Pt k)) := by
  have e : (fun t => Fin.append v z (Fin.natAdd m t)) = z :=
    funext fun t => Fin.append_right v z t
  show (asReal (-(gapRound g h (fun t => Fin.append v z (Fin.natAdd m t)))),
    asReal (0 : Pt k)) = _
  rw [e]

lemma round_principal (g h : Orbit (m + m') d k) (z : Pt m') (y : Pt m) :
    DH.principal (slice (roundOrbit g h) z) y = 0 := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · show (roundOrbit g h).X (Fin.append y z) - (roundOrbit g h).X (Fin.append 0 z) = 0
    rw [show (roundOrbit g h).X (Fin.append y z) = asReal (-(gapRound g h z)) from
        congrArg Prod.fst (round_at g h y z),
      show (roundOrbit g h).X (Fin.append 0 z) = asReal (-(gapRound g h z)) from
        congrArg Prod.fst (round_at g h 0 z),sub_self]
  · exact DH.high.affine (Affine.const (asReal (0 : Pt k) i)) y

/-- Right multiplication by the lattice polynomial does not change the
class of a point. -/
lemma round_equivalent (F : Test d k) (g h : Orbit (m + m') d k) (v : Pt m)
    (z : Pt m') :
    Signal.equivalent F H₀ (DH.pointAt g (Fin.append v z))
      (DH.pointAt (DH.product F.G g (roundOrbit g h)) (Fin.append v z)) := by
  have e : DH.pointAt (DH.product F.G g (roundOrbit g h)) (Fin.append v z) =
      F.G.prod (DH.pointAt g (Fin.append v z))
        (DH.pointAt (roundOrbit g h) (Fin.append v z)) := rfl
  rw [e,round_at]
  exact Signal.equivalent.right_lattice F _ _ _

/-- The horizontal gap after the rounding. -/
lemma rounded_gap (G : Law d k) (g h : Orbit (m + m') d k) (v : Pt m) (z : Pt m')
    (i : Fin d) :
    (gapOrbit (DH.product G g (roundOrbit g h)) h).X (Fin.append v z) i =
      gapAt g h z i - (gapRound g h z i : ℝ) := by
  rw [gap_at]
  have e : (DH.product G g (roundOrbit g h)).X (Fin.append 0 z) =
      g.X (Fin.append 0 z) + asReal (-(gapRound g h z)) :=
    congrArg (fun p => g.X (Fin.append 0 z) + p)
      (congrArg Prod.fst (round_at g h (0 : Pt m) z))
  rw [e]
  simp only [gapAt,asReal,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Int.cast_neg]
  ring

lemma rounded_gap_bound (G : Law d k) (g h : Orbit (m + m') d k) (v : Pt m)
    (z : Pt m') (i : Fin d) :
    |(gapOrbit (DH.product G g (roundOrbit g h)) h).X (Fin.append v z) i| ≤
      1 + ∑ t, |(z t : ℝ)| := by
  rw [rounded_gap]
  exact gap_round_bound g h z i

/-- `recover_two` after the rounding: the class of the first orbit at a
point is that of the second orbit, multiplied on the left by a horizontal
term of size at most `1 + sum |z t|` and corrected by a central term. -/
theorem recover_rounded (F : Test d k) (g h : Orbit (m + m') d k)
    (hs : ∀ z y, Signal.ModCenter H₀ (DH.principal (slice g z) y)
      (DH.principal (slice h z) y)) (v : Pt m) (z : Pt m') :
    Signal.equivalent F H₀ (DH.pointAt g (Fin.append v z))
      (DH.bump (DH.pointAt (DH.product F.G
          (gapOrbit (DH.product F.G g (roundOrbit g h)) h) h) (Fin.append v z))
        (twoLower F.G (DH.product F.G g (roundOrbit g h)) h v z)) := by
  have hs' : ∀ z y, Signal.ModCenter H₀
      (DH.principal (slice (DH.product F.G g (roundOrbit g h)) z) y)
      (DH.principal (slice h z) y) := by
    intro z' y
    have e : DH.principal (slice (DH.product F.G g (roundOrbit g h)) z') y =
        F.G.prod (DH.principal (slice g z') y)
          (DH.principal (slice (roundOrbit g h) z') y) :=
      DH.principal.product (slice g z') (slice (roundOrbit g h) z') F.G y
    rw [e,round_principal,Law.prod_zero]
    exact hs z' y
  exact (round_equivalent F g h v z).trans
    ((recover_two F.G (DH.product F.G g (roundOrbit g h)) h hs' v z).agrees F)

variable {F : Test d k} {K₀ : Vec d →ₗ[ℝ] Vec d} {q : ℕ} {L : ℝ} {gs : Orbit n d k}
  {Φ : AffSite n (m + m')} {W : Progressions m} {g : Orbit (m + m') d k}
  {Hs : Fin m → ℕ} {hs : ∀ j, 0 < Hs j}

/-- The composed orbit of a `Top` structure, on the window. -/
def topComposed
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0)) :
    Orbit (m + m') d k :=
  windowComposed F.G T₀.e T₀.r₀ gs Φ W K₀ T₀.affine

/-- The orbit of the window in index coordinates, multiplied on the right
by minus the rounded gap to the composed orbit. -/
def topRounded
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0)) :
    Orbit (m + m') d k :=
  DH.product F.G (indexOrbit g W) (roundOrbit (indexOrbit g W) (topComposed T₀))

/-- The principal parts in the kept variables agree for every value of the
frozen ones. -/
lemma window_principal
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (h₀ : gs.X 0 = 0) (z : Pt m') (y : Pt m) :
    Signal.ModCenter H₀ (DH.principal (slice (indexOrbit g W) z) y)
      (DH.principal (slice (topComposed T₀) z) y) := by
  unfold topComposed
  rw [slice_index,slice_composed]
  apply DH.principal.composed T₀.affine h₀ T₀.commute
  intro y'
  rw [principal_frozen g W z 0 y']
  exact T₀.relation y'

/-- DS (5) with the rounded horizontal constant, before the stacking: at
every point of the window the orbit of the sample has the class of the
composed orbit, multiplied on the left by a horizontal term of size at most
`1 + sum |z t|` that depends only on `z`, and corrected by the central term
`twoLower`. -/
theorem top_window_round
    (T₀ : DH.Top F H₀ (⟨m,Hs,hs⟩ : Box) L gs K₀ q (keepPath Φ W 0) (keepOrbit g W 0))
    (h₀ : gs.X 0 = 0) (v : Pt m) (z : Pt m') :
    Signal.equivalent F H₀ (DH.pointAt g (Fin.append (W.point v) z))
      (DH.bump (DH.pointAt (DH.product F.G
          (gapOrbit (topRounded T₀) (topComposed T₀)) (topComposed T₀)) (Fin.append v z))
        (twoLower F.G (topRounded T₀) (topComposed T₀) v z)) := by
  have hr := recover_rounded F (indexOrbit g W) (topComposed T₀)
    (fun z' y => window_principal T₀ h₀ z' y) v z
  rw [index_at] at hr
  exact hr

end DX
end FourTerm
