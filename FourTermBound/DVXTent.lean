module

public import FourTermBound.DVXTile

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG

/-- The linear interpolation of a sequence indexed by the integers. -/
def lerp (a : ℤ → ℝ) (t : ℝ) : ℝ := a ⌊t⌋ * (1 - Int.fract t) + a (⌊t⌋+1) * Int.fract t

lemma lerp_cap {a : ℤ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (t : ℝ) :
    0 ≤ lerp a t ∧ lerp a t ≤ 1 := by
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  unfold lerp
  constructor
  · exact add_nonneg (mul_nonneg (ha _).1 (sub_nonneg.mpr h1)) (mul_nonneg (ha _).1 h0)
  · have h2 := mul_le_mul_of_nonneg_right (ha ⌊t⌋).2 (sub_nonneg.mpr h1)
    have h3 := mul_le_mul_of_nonneg_right (ha (⌊t⌋+1)).2 h0
    linarith only [h2,h3]

lemma lerp_same (a : ℤ → ℝ) {s t : ℝ} (h : ⌊s⌋ = ⌊t⌋) :
    lerp a t - lerp a s = (a (⌊s⌋+1) - a ⌊s⌋) * (t - s) := by
  have e1 : Int.fract t = t - (⌊s⌋:ℝ) := by
    rw [h]
    exact (Int.self_sub_floor t).symm
  have e2 : Int.fract s = s - (⌊s⌋:ℝ) := (Int.self_sub_floor s).symm
  unfold lerp
  rw [← h,e1,e2]
  ring

lemma lerp_next (a : ℤ → ℝ) {s t : ℝ} (h : ⌊t⌋ = ⌊s⌋+1) :
    lerp a t - lerp a s = (a (⌊s⌋+1) - a ⌊s⌋) * (1 - Int.fract s) +
      (a (⌊s⌋+1+1) - a (⌊s⌋+1)) * Int.fract t := by
  unfold lerp
  rw [h]
  ring

lemma lerp_lip_le {a : ℤ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) {s t : ℝ} (hst : s ≤ t) :
    |lerp a t - lerp a s| ≤ t - s := by
  have hd (i j : ℤ) : |a i - a j| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith only [(ha i).1,(ha j).2]
    · linarith only [(ha i).2,(ha j).1]
  by_cases hbig : 1 ≤ t - s
  · have h1 := lerp_cap ha t
    have h2 := lerp_cap ha s
    rw [abs_le]
    constructor
    · linarith only [h1.1,h2.2,hbig]
    · linarith only [h1.2,h2.1,hbig]
  have hlt : t ≤ s + 1 := by linarith only [not_le.mp hbig]
  have hm : ⌊s⌋ ≤ ⌊t⌋ := Int.floor_mono hst
  have hM : ⌊t⌋ ≤ ⌊s⌋ + 1 := by
    have h3 := Int.floor_mono hlt
    rwa [Int.floor_add_one] at h3
  rcases (by omega : ⌊t⌋ = ⌊s⌋ ∨ ⌊t⌋ = ⌊s⌋+1) with h | h
  · rw [lerp_same a h.symm,abs_mul,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hst) (hd _ _)
  · rw [lerp_next a h]
    have hfs1 := (Int.fract_lt_one s).le
    have hft0 := Int.fract_nonneg t
    have e1 := Int.self_sub_floor s
    have e2 := Int.self_sub_floor t
    have hc : ((⌊t⌋:ℤ):ℝ) = (⌊s⌋:ℝ) + 1 := by
      rw [h,Int.cast_add,Int.cast_one]
    have hA := abs_le.mp (hd (⌊s⌋+1) ⌊s⌋)
    have hB := abs_le.mp (hd (⌊s⌋+1+1) (⌊s⌋+1))
    have p1 := mul_le_mul_of_nonneg_right hA.2 (sub_nonneg.mpr hfs1)
    have p2 := mul_le_mul_of_nonneg_right hA.1 (sub_nonneg.mpr hfs1)
    have p3 := mul_le_mul_of_nonneg_right hB.2 hft0
    have p4 := mul_le_mul_of_nonneg_right hB.1 hft0
    rw [abs_le]
    constructor
    · linarith only [p2,p4,e1,e2,hc]
    · linarith only [p1,p3,e1,e2,hc]

/-- The interpolation of a sequence with values in `[0,1]` has Lipschitz
constant one. -/
lemma lerp_lip {a : ℤ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (s t : ℝ) :
    |lerp a s - lerp a t| ≤ |s - t| := by
  rcases le_total s t with h | h
  · rw [abs_sub_comm (lerp a s) (lerp a t),abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h)]
    exact lerp_lip_le ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact lerp_lip_le ha h

lemma lerp_shift {a : ℤ → ℝ} (z : ℤ) (ha : ∀ j, a (j+z) = a j) (t : ℝ) :
    lerp a (t + (z:ℝ)) = lerp a t := by
  have e : ⌊t⌋ + z + 1 = ⌊t⌋ + 1 + z := by ring
  unfold lerp
  rw [Int.floor_add_intCast,Int.fract_add_intCast,e,ha,ha]

variable {n : ℕ} [NeZero n]

/-- The indicator of a residue class of the integers. -/
def bump (n : ℕ) (i : ZMod n) (j : ℤ) : ℝ := if (j : ZMod n) = i then 1 else 0

omit [NeZero n] in
lemma bump_cap (i : ZMod n) (j : ℤ) : 0 ≤ bump n i j ∧ bump n i j ≤ 1 := by
  unfold bump
  split <;> norm_num

omit [NeZero n] in
lemma bump_shift (i : ZMod n) (z j : ℤ) : bump n i (j + (n:ℤ)*z) = bump n i j := by
  unfold bump
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]

lemma bump_sum (j : ℤ) : ∑ i : ZMod n, bump n i j = 1 := by
  simp [bump]

/-- The tent of the class `i`: a function of period one that is the
linear interpolation, on the mesh of step `1/n`, of the indicator of the
mesh points of the class `i`. -/
def tent (n : ℕ) (i : ZMod n) (x : ℝ) : ℝ := lerp (bump n i) ((n:ℝ)*x)

/-- The tents are a partition of unity. -/
lemma tent_sum (x : ℝ) : ∑ i : ZMod n, tent n i x = 1 := by
  unfold tent lerp
  rw [sum_add_distrib,← sum_mul,← sum_mul,bump_sum,bump_sum]
  ring

omit [NeZero n] in
lemma tent_cap (i : ZMod n) (x : ℝ) : 0 ≤ tent n i x ∧ tent n i x ≤ 1 :=
  lerp_cap (bump_cap i) _

/-- A tent as a wide pulse with Lipschitz constant `n`. -/
def tentPulse (n : ℕ) [NeZero n] (i : ZMod n) : Tile.Wide (n:ℝ) where
  read := tent n i
  cap x := tent_cap i x
  period x a := by
    have e : (n:ℝ)*(a:ℝ) = (((n:ℤ)*a : ℤ) : ℝ) := by rw [Int.cast_mul,Int.cast_natCast]
    unfold tent
    rw [mul_add,e]
    exact lerp_shift ((n:ℤ)*a) (fun j => bump_shift i a j) _
  lip x y := by
    unfold tent
    exact (lerp_lip (bump_cap i) _ _).trans (le_of_eq (by
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]))

omit [NeZero n] in
lemma tent_near {i : ZMod n} {x : ℝ} (h : 0 < tent n i x) :
    ∃ k : ℤ, (k : ZMod n) = i ∧ |(n:ℝ)*x - k| ≤ 1 := by
  have e := Int.self_sub_floor ((n:ℝ)*x)
  have f0 := Int.fract_nonneg ((n:ℝ)*x)
  have f1 := (Int.fract_lt_one ((n:ℝ)*x)).le
  by_cases h1 : ((⌊(n:ℝ)*x⌋ : ℤ) : ZMod n) = i
  · refine ⟨⌊(n:ℝ)*x⌋,h1,?_⟩
    rw [abs_le]
    constructor
    · linarith only [e,f0]
    · linarith only [e,f1]
  by_cases h2 : ((⌊(n:ℝ)*x⌋+1 : ℤ) : ZMod n) = i
  · refine ⟨⌊(n:ℝ)*x⌋+1,h2,?_⟩
    rw [abs_le,Int.cast_add,Int.cast_one]
    constructor
    · linarith only [e,f0]
    · linarith only [e,f1]
  exfalso
  unfold tent lerp bump at h
  rw [ite_eq_right h1,ite_eq_right h2,zero_mul,zero_mul,add_zero] at h
  exact lt_irrefl _ h

/-- Two points where the same tent is positive have close waves. -/
lemma tent_close {i : ZMod n} {x y : ℝ} (hx : 0 < tent n i x) (hy : 0 < tent n i y) :
    ‖wave x - wave y‖ ≤ 16/(n:ℝ) := by
  obtain ⟨k,hk,hkx⟩ := tent_near hx
  obtain ⟨l,hl,hly⟩ := tent_near hy
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiv : (n:ℤ) ∣ k - l :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (k - l) n).mp (by rw [Int.cast_sub,hk,hl,sub_self])
  obtain ⟨m,hm⟩ := hdiv
  have hcast : (k:ℝ) - (l:ℝ) = (n:ℝ) * (m:ℝ) := by exact_mod_cast hm
  have hwx : wave x = wave (y + (x - y - (m:ℝ))) := by
    have ht := wave.add (y + (x - y - (m:ℝ))) ((m:ℤ):ℝ)
    rw [wave.integer,mul_one] at ht
    rw [← ht]
    congr 1
    ring
  have h1 := abs_le.mp hkx
  have h2 := abs_le.mp hly
  have hub : (x - y - (m:ℝ)) * (n:ℝ) ≤ 2 := by linarith only [h1.2,h2.1,hcast]
  have hlb : -(x - y - (m:ℝ)) * (n:ℝ) ≤ 2 := by linarith only [h1.1,h2.2,hcast]
  have habs : |x - y - (m:ℝ)| ≤ 2/(n:ℝ) := by
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ hN]
      exact hlb
    · rw [le_div_iff₀ hN]
      exact hub
  rw [hwx]
  refine (wave.variation _ _).trans ?_
  rw [add_sub_cancel_left]
  have e8 : 8*(2/(n:ℝ)) = 16/(n:ℝ) := by ring
  linarith only [habs,e8]

end DX
end FourTerm
