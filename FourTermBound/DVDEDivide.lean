module

public import FourTermBound.DVDDTarget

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

def down (q : ℕ) (X : Line n d) : Line n d where
  toFun y := (q:ℝ)⁻¹ • X y
  map_zero' := by simp
  map_add' := by intros; simp [smul_add]

lemma down_at (q : ℕ) (X : Line n d) (y : Pt n) :
    down q X y = (q:ℝ)⁻¹ • X y := rfl

lemma down_slow (hq : 0 < q) (h : Slow I L Y) :
    Slow I L (fun y => (q:ℝ)⁻¹ • Y y) := by
  have ht : (1:ℝ) ≤ q := by exact_mod_cast hq
  intro y hy i
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<q)]
  exact (div_le_self (abs_nonneg _) ht).trans (h _ hy i)

lemma down_price (h : RationalAt L Y) (hq : 0 < q) (hh : (q:ℝ) ≤ exp r) :
    RationalAt (r+L) (fun y => (q:ℝ)⁻¹ • Y y) := by
  obtain ⟨v,hv,hv',U,hU,he⟩ := h
  refine ⟨q*v,Nat.mul_pos hq hv,denom_prod hh hv',U,?_,he⟩
  intro y
  dsimp only
  rw [hU]
  ext i
  simp only [DQ.frac,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
  field_simp

lemma down_pure (q : ℕ) (h : Pure Y) : Pure fun y => (q:ℝ)⁻¹ • Y y :=
  ⟨fun j => (h.quad j).mul_left _,by rw [h.zero,smul_zero],fun y => by rw [h.even]⟩

lemma high_scale (h : Quadratic Z) (q : ℕ) (y : Pt I.n) :
    high (fun z => Z (q • z)) y = ((q^2:ℕ):ℝ) * high Z y := by
  obtain ⟨U,hU⟩ := h
  have h₁ (x : Pt I.n) : high (fun z => U.eval z) x = DK.bilinear U x x := by
    simp [high,Quad.eval,DK.bilinear,sum_neg_distrib]
    ring
  have h₂ : high (fun z => Z (q • z)) y = high (fun z => U.eval z) (q • y) := by
    simp only [high,← hU,smul_neg,smul_zero]
  rw [h₂,h₁,show high Z y = DK.bilinear U y y by simpa only [hU] using h₁ y]
  simp only [DK.bilinear,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    Nat.cast_pow,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end DE
end FourTerm
