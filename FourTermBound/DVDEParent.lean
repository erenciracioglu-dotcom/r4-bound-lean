module

public import FourTermBound.DVDEDivide

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Line I.n d} {Z : Pt I.n → ℝ} {Y : Pt I.n → Vec d}

lemma cross_smul (G : Law d 1) (a : ℝ) (E K : Vec d) :
    G.cross (a • E) (a • K) 0 = a^2 * G.cross E K 0 := by
  simp only [Law.cross,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma scale_corr (G : Law d 1) (q : ℕ) (E K A : Vec d) :
    correction G ((q:ℝ)⁻¹ • E) ((q:ℝ)⁻¹ • K) ((q:ℝ)⁻¹ • A) 0 =
      ((q^2:ℕ):ℝ)⁻¹ * correction G E K A 0 := by
  simp only [correction,← smul_add,Pi.add_apply,cross_smul,Nat.cast_pow,inv_pow,mul_add]

lemma rescale {S : Finset (Pt d)} (h : K ∈ Signal.nullspace S) (a : ℝ) :
    a • K ∈ Signal.nullspace S := by
  intro j hj
  rw [show rowValue j (a • K) = a*rowValue j K by
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring]
  rw [h j hj,mul_zero]

def sped (q : ℕ) (X : Line n d) : Line n d where
  toFun y := X (q • y)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

lemma slower (hq : 0 < q) (y : Pt I.n) :
    (q:ℝ)⁻¹ • sped q X y = X y := by
  change (q:ℝ)⁻¹ • X (q • y) = _
  rw [map_nsmul]
  ext i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,nsmul_eq_mul]
  field_simp

def from_child (hz : Quadratic Z) (hq : 0 < q) (hc : (q:ℝ) ≤ exp r) (hr : 0 ≤ r)
    (C : DD.Output I G (sped q X) (fun z => Z (q • z)) L) :
    DD.Output I G X Z (2*r+L) := by
  have h₁ : L ≤ 2*r+L := by linarith only [hr]
  have h₂ : ((q^2:ℕ):ℝ) ≤ exp (2*r) := by
    rw [Nat.cast_pow,two_mul,exp_add,sq]
    exact mul_self_le_mul_self (by positivity) hc
  have ht (y : Pt I.n) :
      X y - down q C.E y - down q C.A y =
        (q:ℝ)⁻¹ • (sped q X y-C.E y-C.A y) := by
    rw [smul_sub,smul_sub,slower hq,down_at,down_at]
  refine ⟨C.R,fun s hs i => (C.low s hs i).trans (exp_monotone h₁),C.iso,
    down q C.E,down q C.A,(down_slow hq C.es).raise h₁,
    (down_price C.ar hq hc).raise (by linarith only [hr]),fun y => ?_,
    fun y => ((q^2:ℕ):ℝ)⁻¹ • C.z y, fun y => ((q^2:ℕ):ℝ)⁻¹ • C.t y,
    (down_slow (pow_pos hq 2) C.zs).raise h₁,down_price C.tr (pow_pos hq 2) h₂,
    down_pure _ C.zp,down_pure _ C.tp,fun y => ?_⟩
  · rw [ht]
    exact rescale (C.fits y) _
  have he := C.equation y
  rw [high_scale hz q] at he
  rw [ht,down_at,down_at,scale_corr]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← mul_add,← he,mul_sub,inv_mul_cancel_left₀ (by positivity : ((q^2:ℕ):ℝ) ≠ 0)]

end DE
end FourTerm
