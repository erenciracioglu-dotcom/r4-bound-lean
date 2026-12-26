module

public import FourTermBound.DVXQuadLip
public import FourTermBound.DVDNInto
public import FourTermBound.DVDNDrawn
public import FourTermBound.DVDNPolarScale
public import FourTermBound.DVPolarRead

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw Cubes Cubes.Count

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}
variable {A : Chart p w U}

section slopes

lemma noise_le (j : Fin A.total) : A.noiseWidth j ≤ 1/100 := by
  have ht1 : tau (B p) ≤ 1 := by
    unfold tau
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hs1 : sigma p ≤ 1 := (sigma_tau A.big).trans ht1
  have hT1 : (1:ℝ) ≤ A.total := by exact_mod_cast A.total_pos
  unfold Chart.noiseWidth
  split_ifs
  · unfold jitter
    have hn : (0:ℝ) ≤ I.n := Nat.cast_nonneg _
    rw [div_le_iff₀ (by linarith only [hn])]
    linarith only [ht1,hn]
  · rw [div_le_iff₀ (by linarith only [hT1])]
    linarith only [hs1,hT1]

variable (R : Spatial A)

/-- Every slope of the sampled affine map, in normalized coordinates, is at
most one. -/
lemma slope_le_one (i : Fin I.n) (j : Fin A.total) : |R.slope i j| ≤ 1 := by
  have ht0 : 0 < tau (B p) := exp_pos _
  have ht1 : tau (B p) ≤ 1 := by
    unfold tau
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hw := noise_le (A:=A) j
  have hx : |A.pitch i (some j) * (R.X i (some j):ℝ) -
      (if j.val = i.val then tau (B p)/4 else 0)| ≤ A.noiseWidth j := R.hx i (some j)
  have hy : |A.pitch i (some j) * (R.Y i (some j):ℝ) - 0| ≤ A.noiseWidth j :=
    R.hy i (some j)
  have hl : 0 ≤ (if j.val = i.val then tau (B p)/4 else 0) ∧
      (if j.val = i.val then tau (B p)/4 else 0) ≤ 1/4 := by
    split_ifs <;> constructor <;> linarith only [ht0,ht1]
  have hs : R.slope i j = A.pitch i (some j) * (R.X i (some j):ℝ) +
      A.pitch i (some j) * (R.Y i (some j):ℝ) := by
    simp only [Spatial.slope,Spatial.col,Int.cast_add,mul_add]
  rw [hs,abs_le]
  have x1 := abs_le.mp hx
  have y1 := abs_le.mp hy
  constructor <;> linarith only [x1.1,x1.2,y1.1,y1.2,hl.1,hl.2,hw]

/-- Two parameters that are close relative to the sides of the parameter box
have close sites in normalized coordinates. -/
lemma site_move {η : ℝ} {z z' : Pt A.total}
    (hc : ∀ j, |(z j:ℝ) - z' j| ≤ η * A.sides j) (i : Fin I.n) :
    |FourTerm.normalized I (R.site z) i - FourTerm.normalized I (R.site z') i| ≤
      A.total * η := by
  have e : FourTerm.normalized I (R.site z) i - FourTerm.normalized I (R.site z') i =
      ∑ j, R.slope i j * (Spatial.label A z j - Spatial.label A z' j) := by
    change (R.site z i:ℝ)/I.H i - (R.site z' i:ℝ)/I.H i = _
    rw [R.raw,R.raw,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin A.total)),
      |R.slope i j * (Spatial.label A z j - Spatial.label A z' j)| ≤ η := by
    intro j _
    have hS : (0:ℝ) < A.sides j := by exact_mod_cast A.side_pos j
    have hl : |Spatial.label A z j - Spatial.label A z' j| ≤ η := by
      rw [Spatial.label,Spatial.label,← sub_div,abs_div,abs_of_pos hS,div_le_iff₀ hS]
      exact hc j
    rw [abs_mul]
    calc |R.slope i j| * |Spatial.label A z j - Spatial.label A z' j| ≤ 1 * η :=
          mul_le_mul (slope_le_one R i j) hl (abs_nonneg _) zero_le_one
      _ = η := one_mul η
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end slopes

section polynomials

/-- The homogeneous coordinate with the `j`-th variable removed. -/
def restPart (A : Chart p w U) (z : Pt A.total) (j : Fin A.total)
    (v : Option (Fin A.total)) : ℤ :=
  if v = some j then 0 else A.homogeneous z v

/-- The indicator of the `j`-th variable. -/
def linePart {n : ℕ} (j : Fin n) (v : Option (Fin n)) : ℤ := if v = some j then 1 else 0

lemma homog_update (z : Pt A.total) (j : Fin A.total) (s : ℤ) (v : Option (Fin A.total)) :
    A.homogeneous (Function.update z j s) v = restPart A z j v + linePart j v * s := by
  unfold restPart linePart
  cases v with
  | none => simp [Chart.homogeneous]
  | some i =>
    by_cases hi : i = j
    · subst hi
      simp [Chart.homogeneous]
    · simp [Chart.homogeneous,hi]

lemma atMono_update (z : Pt A.total) (j : Fin A.total) (s : ℤ) (m : Mono A.total) :
    atMono (A.homogeneous (Function.update z j s)) m =
      restPart A z j m.val.1 * restPart A z j m.val.2 +
      (restPart A z j m.val.1 * linePart j m.val.2 +
        linePart j m.val.1 * restPart A z j m.val.2) * s +
      linePart j m.val.1 * linePart j m.val.2 * s^2 := by
  rw [atMono,homog_update,homog_update]
  ring

/-- A real combination of the monomials of degree at most two. -/
def errPoly (A : Chart p w U) (c : Mono A.total → ℝ) (z : Pt A.total) : ℝ :=
  ∑ m, (atMono (A.homogeneous z) m : ℝ) * c m

lemma mono_coord_quad (c : Mono A.total → ℝ) : CoordQuad A.total (errPoly A c) := by
  intro z j
  refine ⟨∑ m : Mono A.total,
      ((restPart A z j m.val.1 * restPart A z j m.val.2 : ℤ) : ℝ) * c m,
    ∑ m : Mono A.total, ((restPart A z j m.val.1 * linePart j m.val.2 +
      linePart j m.val.1 * restPart A z j m.val.2 : ℤ) : ℝ) * c m,
    ∑ m : Mono A.total,
      ((linePart j m.val.1 * linePart j m.val.2 : ℤ) : ℝ) * c m,fun s => ?_⟩
  rw [errPoly,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [atMono_update]
  push_cast
  ring

lemma homog_dvd {q : ℕ} {z z' : Pt A.total} (hq : ∀ j, (q:ℤ) ∣ z j - z' j)
    (v : Option (Fin A.total)) : (q:ℤ) ∣ A.homogeneous z v - A.homogeneous z' v := by
  cases v with
  | none => simp [Chart.homogeneous]
  | some i => exact hq i

lemma atMono_dvd {q : ℕ} {z z' : Pt A.total} (hq : ∀ j, (q:ℤ) ∣ z j - z' j)
    (m : Mono A.total) :
    (q:ℤ) ∣ atMono (A.homogeneous z) m - atMono (A.homogeneous z') m := by
  have e : atMono (A.homogeneous z) m - atMono (A.homogeneous z') m =
      A.homogeneous z m.val.1 * (A.homogeneous z m.val.2 - A.homogeneous z' m.val.2) +
      (A.homogeneous z m.val.1 - A.homogeneous z' m.val.1) * A.homogeneous z' m.val.2 := by
    rw [atMono,atMono]
    ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left (homog_dvd hq _) _) (Dvd.dvd.mul_right (homog_dvd hq _) _)

end polynomials

/-- Along the path of a sample the heights are integer polynomials of the
parameter, of degree at most two, and the chart errors are real polynomials of
degree at most two that stay small on the whole parameter box. -/
def PathData (A : Chart p w U) (R : Drawn A) : Prop :=
  ∃ (N : Mono A.total → Fin d → ℤ) (Er : Mono A.total → Fin d → ℝ),
    ∀ z ∈ A.box.sites, ∀ k,
      height A (R.R.site z) k = ∑ m, atMono (A.homogeneous z) m * N m k ∧
      LiftLaw.error A (R.R.site z) k = errPoly A (fun m => Er m k) z ∧
      |LiftLaw.error A (R.R.site z) k| ≤ chartWidth (B p) w / 10

/-- Parameters that agree modulo `q` have sites that agree modulo `q`, with
heights that agree modulo `q`. -/
lemma path_match {q : ℕ} {R : Drawn A} (hR : PathData A R) {z z' : Pt A.total}
    (hz : z ∈ A.box.sites) (hz' : z' ∈ A.box.sites) (hq : ∀ j, (q:ℤ) ∣ z j - z' j) :
    matchesAt A q (R.R.site z) (R.R.site z') := by
  obtain ⟨N,_,hP⟩ := hR
  have hq' : ∀ j, (q:ℤ) ∣ z' j - z j := fun j => (dvd_sub_comm).mp (hq j)
  constructor
  · intro i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have e : R.R.site z' i - R.R.site z i = ∑ j, R.R.col i j * (z' j - z j) := by
      simp only [Spatial.site,Spatial.lin,Pi.add_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hq' j) _
  · intro k
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,(hP z' hz' k).1,(hP z hz k).1,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ => ?_
    rw [← sub_mul]
    exact Dvd.dvd.mul_right (atMono_dvd hq' m) _

/-- Parameters that are close relative to the sides have close normalized
chart errors. -/
lemma path_error {η : ℝ} (hv : 0 < chartWidth (B p) w) {R : Drawn A}
    (hR : PathData A R) (hη : 0 ≤ η) {z z' : Pt A.total}
    (hz : z ∈ A.box.sites) (hz' : z' ∈ A.box.sites)
    (hc : ∀ j, |(z j:ℝ) - z' j| ≤ η * A.sides j) (k : Fin d) :
    |normalizedError A (R.R.site z) k - normalizedError A (R.R.site z') k| ≤
      8 * A.total * η := by
  obtain ⟨_,Er,hP⟩ := hR
  have hg : CoordQuad A.total (errPoly A (fun m => Er m k / chartWidth (B p) w)) :=
    mono_coord_quad _
  have he : ∀ y ∈ A.box.sites, normalizedError A (R.R.site y) k =
      errPoly A (fun m => Er m k / chartWidth (B p) w) y := by
    intro y hy
    rw [normalizedError,(hP y hy k).2.1,errPoly,errPoly,Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hM : ∀ y : Pt A.total, (∀ j, 0 ≤ y j ∧ y j < A.sides j) →
      |errPoly A (fun m => Er m k / chartWidth (B p) w) y| ≤ 1/10 := by
    intro y hy
    have hy' : y ∈ A.box.sites := (A.box.mem y).mpr hy
    rw [← he y hy',normalizedError,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    have h3 := (hP y hy' k).2.2
    linarith only [h3]
  have hfin := coord_quad_lip hg hM hη ((A.box.mem z).mp hz) ((A.box.mem z').mp hz') hc
  rw [he z hz,he z' hz']
  linarith only [hfin]

/-- DP section 3, pointwise form. A twist at budget `r` has a modulus
`q ≤ exp r` such that, along the path of any sample with `PathData`, it moves
by at most `exp r * (8 * total * η)` between two parameters of the box that
agree modulo `q` and differ by at most `η` times the sides. -/
theorem twist_freeze {r : ℝ} {τ : Pt I.n → ℂ} (ht : Twist A r τ) (hr : 0 ≤ r)
    (hv : 0 < chartWidth (B p) w) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp r ∧ ∀ η : ℝ, 0 ≤ η → ∀ R : Drawn A, PathData A R →
      ∀ z ∈ A.box.sites, ∀ z' ∈ A.box.sites, (∀ j, (q:ℤ) ∣ z j - z' j) →
      (∀ j, |(z j:ℝ) - z' j| ≤ η * A.sides j) →
      ‖τ (R.R.site z) - τ (R.R.site z')‖ ≤ exp r * (8 * A.total * η) := by
  rcases ht.2 with h1 | ⟨_,q,hq0,hq1,hL⟩
  · refine ⟨1,one_pos,?_,?_⟩
    · rw [Nat.cast_one]
      exact Real.one_le_exp hr
    · intro η hη R _ z hz z' hz' _ _
      rw [h1 _ (R.R.into hz),h1 _ (R.R.into hz'),sub_self,norm_zero]
      exact mul_nonneg (exp_pos _).le
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hη)
  · refine ⟨q,hq0,hq1,?_⟩
    intro η hη R hR z hz z' hz' hq hc
    have hT0 : (0:ℝ) ≤ 8 * A.total * η :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hη
    refine hL _ (R.R.into hz) _ (R.R.into hz') (path_match hR hz hz' hq) _ hT0 ?_ ?_
    · intro i
      have h0 : (0:ℝ) ≤ A.total * η := mul_nonneg (Nat.cast_nonneg _) hη
      have h2 := site_move R.R hc i
      linarith only [h0,h2]
    · intro k
      exact path_error hv hR hη hz hz' hc k

end DX
end FourTerm
