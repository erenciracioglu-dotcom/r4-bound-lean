module

public import FourTermBound.DVXScale

@[expose] public section

/-!
# A factor on a piece is a factor on the whole progression

Written by Claude (step C4 for `SampleContacts`; DS section 2, "In referring
the formulas back from an affine slice, divide linear and quadratic
homogeneous terms by the step and its square"). A factor of a scalar partner
involves only homogeneous data: the slopes of the path and the principal part
of the orbit. If these are, on a small box, the data of a larger box read at
the multiples of `s`, then dividing the linear terms by `s` and the quadratic
terms by `s^2` gives a factor on the larger box, at a level that pays for `s`
and for the ratio of the sides.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DX
open DH DK

variable {n m d k f : ℕ}

lemma cross_smul (G : Law d k) (c : ℝ) (x y : Vec d) :
    G.cross (c • x) (c • y) = (c^2) • G.cross x y := by
  funext j
  simp only [Law.cross,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

lemma correction_smul (G : Law d k) (c : ℝ) (e v r : Vec d) :
    correction G (c • e) (c • v) (c • r) = (c^2) • correction G e v r := by
  unfold correction
  rw [← smul_add,cross_smul,cross_smul,smul_add]

lemma rowValue_smul (b : Pt d) (c : ℝ) (z : Vec d) :
    rowValue b (c • z) = c * rowValue b z := by
  simp only [rowValue,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma residual_smul (a : ScalarPartner n) (u : Pt k) (G : Law d k) (c : ℝ)
    (e v r : Twin d a.d) :
    a.residual u G (c • e) (c • v) (c • r) = c^2 * a.residual u G e v r := by
  unfold ScalarPartner.residual
  rw [Prod.smul_fst,Prod.smul_fst,Prod.smul_fst,Prod.smul_snd,Prod.smul_snd,Prod.smul_snd,
    correction_smul,correction_smul,rowValue_smul,Pi.smul_apply,smul_eq_mul]
  ring

lemma zsmul_vec (s : ℕ) (v : Vec d) : (s:ℤ) • v = (s:ℝ) • v := by
  funext t
  rw [Pi.smul_apply,Pi.smul_apply,zsmul_eq_mul,smul_eq_mul,Int.cast_natCast]

/-- A pure map is homogeneous of degree two. -/
lemma pure_smul {z : Pt m → Vec d} (h : Pure z) (s : ℤ) (y : Pt m) :
    z (s • y) = ((s:ℝ)^2) • z y := by
  funext j
  obtain ⟨Q,hQ⟩ := h.quad j
  have h0 : (fun x => z x j) 0 = 0 := by
    show z 0 j = 0
    rw [h.zero]
    rfl
  have he : ∀ x, (fun x => z x j) (-x) = (fun x => z x j) x := fun x => by
    show z (-x) j = z x j
    rw [h.even]
  have e1 : z (s • y) j = ∑ a, ∑ b, Q.q a b * (((s • y) a:ℤ):ℝ) * (((s • y) b:ℤ):ℝ) :=
    pure_form Q hQ h0 he (s • y)
  have e2 : z y j = ∑ a, ∑ b, Q.q a b * (y a:ℝ) * (y b:ℝ) := pure_form Q hQ h0 he y
  rw [Pi.smul_apply,smul_eq_mul,e1,e2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  ring

lemma inv_abs_le {t : ℕ} (ht : 0 < t) : |((t:ℝ))⁻¹| ≤ 1 := by
  have h1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le one_pos h1))]
  exact inv_le_one_of_one_le₀ h1

/-- A rational map divided by a positive integer is rational. -/
lemma rational_scale {L' L : ℝ} {v : Pt m → Vec d} (h : RationalAt L' v) (t : ℕ)
    (ht : 0 < t) (hL : exp L' * t ≤ exp L) :
    RationalAt L (fun y => ((t:ℝ))⁻¹ • v y) := by
  obtain ⟨q,hq,hb,U,hu,hc⟩ := h
  refine ⟨q*t,Nat.mul_pos hq ht,?_,U,fun y => ?_,hc⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg t)).trans hL
  · show ((t:ℝ))⁻¹ • v y = DQ.frac (q*t) (U y)
    funext i
    rw [Pi.smul_apply,smul_eq_mul,hu y]
    simp only [DQ.frac,Nat.cast_mul]
    rw [inv_mul_eq_div,div_div]

/-- A line multiplied by a real number. -/
def scaleLine (c : ℝ) (e : Line m d) : Line m d where
  toFun y := c • e y
  map_zero' := by rw [map_zero,smul_zero]
  map_add' x y := by rw [map_add,smul_add]

lemma pure_scale {z : Pt m → Vec d} (hz : Pure z) (c : ℝ) : Pure (fun y => c • z y) :=
  ⟨fun j => (hz.quad j).mul_left c,by
    show c • z 0 = 0
    rw [hz.zero,smul_zero],
    fun x => by
      show c • z (-x) = c • z x
      rw [hz.even]⟩

section boxes
variable {H' H : Fin m → ℕ} (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i) {L' L ρ c : ℝ}

include h' in
lemma small_mem (x : Pt m) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ ((H' i - 1 : ℕ) : ℤ)) :
    x ∈ (⟨m,H',h'⟩ : Box).sites := by
  refine (Box.mem (⟨m,H',h'⟩ : Box) x).mpr fun i => ⟨(hx i).1,?_⟩
  have h1 : x i ≤ ((H' i - 1 : ℕ) : ℤ) := (hx i).2
  have h2 := h' i
  show x i < (H' i:ℤ)
  omega

include h' h in
lemma large_mem (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1)) (y : Pt m)
    (hy : y ∈ (⟨m,H,h⟩ : Box).sites) (i : Fin m) :
    |(y i:ℝ)| ≤ ρ * ((H' i - 1 : ℕ) : ℝ) := by
  have hyi := (Box.mem (⟨m,H,h⟩ : Box) y).mp hy i
  have h1 : (0:ℝ) ≤ (y i:ℝ) := by exact_mod_cast hyi.1
  have h2 : (y i:ℝ) ≤ (H i:ℝ) := by exact_mod_cast hyi.2.le
  rw [abs_of_nonneg h1,Nat.cast_sub (h' i),Nat.cast_one]
  exact h2.trans (hr i)

/-- A slow line on the small box, multiplied by a number of size at most one,
is slow on the large box. -/
lemma slow_scale (hρ : 0 ≤ ρ) (hc : |c| ≤ 1)
    (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1)) (hL : (m:ℝ) * ρ * exp L' ≤ exp L)
    (e : Line m d) (he : Slow (⟨m,H',h'⟩ : Box) L' e) :
    Slow (⟨m,H,h⟩ : Box) L (scaleLine c e) := by
  intro y hy t
  have hb := line_extend e (fun i => H' i - 1) hρ
    (fun x hx => he x (small_mem h' x hx)) y (large_mem h' h hr y hy) t
  show |c • e y t| ≤ exp L
  rw [smul_eq_mul,abs_mul]
  calc |c| * |e y t| ≤ 1 * ((m:ℝ) * ρ * exp L') :=
        mul_le_mul hc hb (abs_nonneg _) zero_le_one
    _ = (m:ℝ) * ρ * exp L' := one_mul _
    _ ≤ exp L := hL

/-- A slow pure map on the small box, multiplied by a number of size at most
one, is slow on the large box. -/
lemma slow_scale_pure (hc : |c| ≤ 1)
    (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1))
    (hL : 2 * (m:ℝ)^2 * ρ^2 * exp L' ≤ exp L)
    {z : Pt m → Vec d} (hz : Pure z) (hs : Slow (⟨m,H',h'⟩ : Box) L' z) :
    Slow (⟨m,H,h⟩ : Box) L (fun y => c • z y) := by
  intro y hy t
  have hb := pure_extend (hz.quad t)
    (by
      show z 0 t = 0
      rw [hz.zero]
      rfl)
    (fun x => by
      show z (-x) t = z x t
      rw [hz.even])
    (fun i => H' i - 1)
    (fun x hx => hs x (small_mem h' x hx) t) y (large_mem h' h hr y hy)
  show |c • z y t| ≤ exp L
  rw [smul_eq_mul,abs_mul]
  calc |c| * |z y t| ≤ 1 * (2 * (m:ℝ)^2 * ρ^2 * exp L') :=
        mul_le_mul hc hb (abs_nonneg _) zero_le_one
    _ = 2 * (m:ℝ)^2 * ρ^2 * exp L' := one_mul _
    _ ≤ exp L := hL

/-- The division pair of the small box, divided by `s`, on the large box. -/
def scalePair (s : ℕ) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1)) (hLm : (m:ℝ) * ρ * exp L' ≤ exp L)
    (hLs : exp L' * (s:ℝ) ≤ exp L)
    (V : DivisionPair (⟨m,H',h'⟩ : Box) d f L') : DivisionPair (⟨m,H,h⟩ : Box) d f L where
  e := scaleLine ((s:ℝ))⁻¹ V.e
  r := scaleLine ((s:ℝ))⁻¹ V.r
  E := scaleLine ((s:ℝ))⁻¹ V.E
  D := scaleLine ((s:ℝ))⁻¹ V.D
  es := slow_scale h' h hρ (inv_abs_le hs) hr hLm V.e V.es
  rr := rational_scale V.rr s hs hLs
  Es := slow_scale h' h hρ (inv_abs_le hs) hr hLm V.E V.Es
  Dr := rational_scale V.Dr s hs hLs

variable {s : ℕ} (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1)) (hLm : (m:ℝ) * ρ * exp L' ≤ exp L)
    (hLs : exp L' * (s:ℝ) ≤ exp L)
    (V : DivisionPair (⟨m,H',h'⟩ : Box) d f L')

lemma scalePair_left (y : Pt m) :
    V.left y = (s:ℝ) • (scalePair h' h s hs hρ hr hLm hLs V).left y := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  refine Prod.ext ?_ ?_
  · show V.e y = (s:ℝ) • (((s:ℝ))⁻¹ • V.e y)
    rw [smul_inv_smul₀ hs']
  · show V.E y = (s:ℝ) • (((s:ℝ))⁻¹ • V.E y)
    rw [smul_inv_smul₀ hs']

lemma scalePair_right (y : Pt m) :
    V.right y = (s:ℝ) • (scalePair h' h s hs hρ hr hLm hLs V).right y := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  refine Prod.ext ?_ ?_
  · show V.r y = (s:ℝ) • (((s:ℝ))⁻¹ • V.r y)
    rw [smul_inv_smul₀ hs']
  · show V.D y = (s:ℝ) • (((s:ℝ))⁻¹ • V.D y)
    rw [smul_inv_smul₀ hs']

lemma scalePair_fast {X X' : Line m d} {Y Y' : Line m f} (y : Pt m)
    (hX : X' y = (s:ℝ) • X y) (hY : Y' y = (s:ℝ) • Y y) :
    V.fast X' Y' y = (s:ℝ) • (scalePair h' h s hs hρ hr hLm hLs V).fast X Y y := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  refine Prod.ext ?_ ?_
  · show X' y - V.e y - V.r y =
      (s:ℝ) • (X y - ((s:ℝ))⁻¹ • V.e y - ((s:ℝ))⁻¹ • V.r y)
    rw [hX,smul_sub,smul_sub,smul_inv_smul₀ hs',smul_inv_smul₀ hs']
  · show Y' y - V.E y - V.D y =
      (s:ℝ) • (Y y - ((s:ℝ))⁻¹ • V.E y - ((s:ℝ))⁻¹ • V.D y)
    rw [hY,smul_sub,smul_sub,smul_inv_smul₀ hs',smul_inv_smul₀ hs']

end boxes

/-- DS section 2, referring a factor back from a piece. Let the slopes of
`P'` and the principal part of `g'` be those of `P` and `g` read at the
multiples of `s`, and let every side of the large box be at most `ρ` times a
side of the small box less one. Then a factor on the small box at level `L'`
gives a factor on the large box at any level `L` that pays for `s^2` and for
`2 m^2 ρ^2`. -/
theorem factor_rescale (a : ScalarPartner n) (u : Pt k) (G : Law d k)
    {H' H : Fin m → ℕ} (h' : ∀ i, 0 < H' i) (h : ∀ i, 0 < H i)
    {L' L ρ : ℝ} {P' P : DI.Sample.Path n m} {g' g : Orbit m d k} {s : ℕ}
    (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hP : ∀ y : Pt m, motion P'.1 y = motion P.1 ((s:ℤ) • y))
    (hg : ∀ y : Pt m, principal g' y = principal g ((s:ℤ) • y))
    (hr : ∀ i, (H i:ℝ) ≤ ρ * ((H' i:ℝ) - 1))
    (hLL : L' ≤ L) (hLs : exp L' * (s:ℝ)^2 ≤ exp L)
    (hLm : (m:ℝ) * ρ * exp L' ≤ exp L)
    (hLq : 2 * (m:ℝ)^2 * ρ^2 * exp L' ≤ exp L)
    (F' : a.Factor u G (⟨m,H',h'⟩ : Box) L' P' g') :
    Nonempty (a.Factor u G (⟨m,H,h⟩ : Box) L P g) := by
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hLs1 : exp L' * (s:ℝ) ≤ exp L :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hs1 (by norm_num)) (exp_pos _).le).trans hLs
  have hLs2 : exp L' * ((s^2:ℕ):ℝ) ≤ exp L := by
    rw [Nat.cast_pow]
    exact hLs
  have hs2 : ((s:ℝ)^2) ≠ 0 := pow_ne_zero 2 hsR.ne'
  have hX : ∀ y : Pt m, direction g' y = (s:ℝ) • direction g y := by
    intro y
    have e := congrArg Prod.fst (hg y)
    show (principal g' y).1 = (s:ℝ) • direction g y
    rw [e]
    show direction g ((s:ℤ) • y) = (s:ℝ) • direction g y
    rw [map_zsmul,zsmul_vec]
  have hY : ∀ y : Pt m, a.onSlope P' y = (s:ℝ) • a.onSlope P y := by
    intro y
    show a.X (motion P'.1 y) = (s:ℝ) • a.X (motion P.1 y)
    rw [hP y,map_zsmul,map_zsmul,zsmul_vec]
  refine ⟨{
    R := F'.R
    low := fun p hp => ⟨fun i => ((F'.low p hp).1 i).trans (exp_le_exp.mpr hLL),
      fun i => ((F'.low p hp).2 i).trans (exp_le_exp.mpr hLL)⟩
    iso := F'.iso
    V := scalePair h' h s hs hρ hr hLm hLs1 F'.V
    fits := ?_
    z := fun y => (((s^2:ℕ):ℝ))⁻¹ • F'.z y
    t := fun y => (((s^2:ℕ):ℝ))⁻¹ • F'.t y
    zs := slow_scale_pure h' h (inv_abs_le (pow_pos hs 2)) hr hLq F'.zp F'.zs
    tr := rational_scale F'.tr (s^2) (pow_pos hs 2) hLs2
    zp := pure_scale F'.zp _
    tp := pure_scale F'.tp _
    equation := ?_ }⟩
  · intro y p hp
    have h0 := F'.fits y p hp
    rw [scalePair_fast h' h hs hρ hr hLm hLs1 F'.V y (hX y) (hY y),Prod.smul_fst,
      Prod.smul_snd,rowValue_smul,rowValue_smul,← mul_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsR.ne'
  · intro y
    have h0 := F'.equation y
    have e1 : (principal g' y).2 = ((s:ℝ)^2) • (principal g y).2 := by
      rw [hg y]
      have hp := pure_smul (Pure.of_principal g) (s:ℤ) y
      simpa only [Int.cast_natCast] using hp
    have e2 : a.Z (motion P'.1 y) = ((s:ℝ)^2) • a.Z (motion P.1 y) := by
      rw [hP y,map_zsmul]
      have hp := pure_smul a.pure (s:ℤ) (motion P.1 y)
      simpa only [Int.cast_natCast] using hp
    rw [e1,e2,scalePair_fast h' h hs hρ hr hLm hLs1 F'.V y (hX y) (hY y),
      scalePair_left h' h hs hρ hr hLm hLs1 F'.V y,
      scalePair_right h' h hs hρ hr hLm hLs1 F'.V y,residual_smul,rowValue_smul,
      Pi.smul_apply,smul_eq_mul] at h0
    show _ = (((s^2:ℕ):ℝ))⁻¹ * F'.z y 0 + (((s^2:ℕ):ℝ))⁻¹ * F'.t y 0
    rw [Nat.cast_pow,← mul_add,← h0,← mul_add,← mul_sub,inv_mul_cancel_left₀ hs2]

end DX
end FourTerm
