module

public import FourTermBound.DVDGPadded

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {H : ℕ} {v : ZMod (4*H)}

def safe (N D : ℕ) (z : Pair) :=
  D*z.1.natAbs ≤ N ∧ D*z.2.natAbs ≤ N

lemma product_cap {a c : ℤ} (ha : D*a.natAbs ≤ N) (hc : c ∈ band u) :
    ((D:ℤ)*(a*c)).natAbs ≤ N*u := by
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_assoc]
  exact Nat.mul_le_mul ha (band_abs.mp hc)

lemma displacement_cap (hz : safe N D z) (hw : w ∈ square u) :
    ((D:ℤ)*value z w).natAbs ≤ 2*N*u := by
  rw [value,mul_add,← sub_neg_eq_add]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_neg,mul_assoc,two_mul]
  exact Nat.add_le_add (product_cap hz.1 (mem_product.mp hw).1)
    (product_cap hz.2 (mem_product.mp hw).2)

def targets (u D : ℕ) (z : Pair) (v : ZMod (4*H)) :=
  (square u).filter fun w => (((D:ℤ)*value z w : ℤ) : ZMod (4*H)) = v

lemma target_same (hz : safe N D z) (hd : 0 < D) (hp : 0 < H) (hH : 3200*N*u ≤ H)
    (hw : w ∈ targets u D z v) (hy : y ∈ targets u D z v) : value z w = value z y := by
  apply mul_left_cancel₀ (by positivity : (D:ℤ) ≠ 0)
  apply pad_unique ((mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm)
  apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
  apply lt_of_le_of_lt (Nat.add_le_add (displacement_cap hz (mem_filter.mp hw).1)
    (displacement_cap hz (mem_filter.mp hy).1))
  rw [Nat.mul_assoc] at hH
  rw [Nat.mul_assoc]
  omega

lemma row_cost (hz : primitive N k z) (hn : 0 < N) (hu : N ≤ u) (hk : 0 < k)
    (hc : (k:ℝ) ≤ exp (2*R)) (hb : 100 ≤ b) (hr : b ≤ R)
    (hl : exp (-b)*H/N ≤ u) (h : safe N D z) (hd : 0 < D)
    (hp : 0 < H) (hH : 3200*(N:ℝ)*u ≤ H) (v : ZMod (4*H)) :
    (↑(4*H:ℕ):ℝ)*(targets u D z v).card ≤ exp (10*R)*((square u).card:ℝ) := by
  apply hz.cap hn hu hk (filter_subset _ _) (fun _ hw _ hy =>
    target_same h hd hp (by exact_mod_cast hH) hw hy) hc hb hr
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (by positivity : (0:ℝ) < N),
    div_le_iff₀ (exp_pos _)] at hl
  exact hl.trans_eq (by ring)

end DG
end FourTerm
