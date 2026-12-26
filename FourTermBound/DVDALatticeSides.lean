module

public import FourTermBound.DVDALatticeFree
public import FourTermBound.DVProgCounts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

open DG.Progression

def scale (k : ℕ) : ℝ := 128*((k:ℝ)+1)
def side (k : ℕ) (x : ℝ) := ⌊1/(scale k*x)⌋₊

lemma scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

lemma side_low (k : ℕ) (hr : 0 < r) :
    1 ≤ r * (scale k * length (side k r) 1) := by
  have ht := scale_pos k
  have hh := (div_lt_iff₀ (mul_pos ht hr)).mp (Nat.lt_floor_add_one (1/(scale k*r)))
  rw [length_one]
  unfold side
  linarith only [hh,mul_nonneg (Nat.cast_nonneg ⌊1/(scale k*r)⌋₊) (mul_pos ht hr).le]

lemma side_high (k : ℕ) (hr : 0 < r) : (side k r:ℝ) * (scale k*r) ≤ 1 := by
  have ht := scale_pos k
  exact (le_div_iff₀ (mul_pos ht hr)).mp (Nat.floor_le (by positivity))

lemma side_product (h : Free F Y ω) (hr : 0 ≤ r) (hh : r*(∏ i, ω i) ≤ 4^k) :
    r ≤ (4*scale k)^k * (∏ i, length (side k (ω i)) 1) := by
  have he := prod_le_prod₀ (s:=univ) (fun _ _ => zero_le_one) (fun i _ => side_low k (h.pos i))
  rw [prod_const_one,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  have hp : 0 ≤ ∏ i, length (side k (ω i)) 1 :=
    prod_nonneg (fun i _ => zero_le_one.trans (length_ge _ zero_le_one))
  have ht := scale_pos k
  calc
    r ≤ r * ((∏ i, ω i)*(scale k^k * ∏ i, length (side k (ω i)) 1)) :=
      le_mul_of_one_le_right hr he
    _ ≤ _ := by
      rw [← mul_assoc,mul_pow,mul_assoc ((4:ℝ)^k)]
      exact mul_le_mul_of_nonneg_right hh (by positivity)

lemma side_sum (hm : m ≤ k)
    {X : Fin m → Pt n} {l : Fin m → ℝ}
    (hl : Free F X l) {v : Pt m}
    (hv : v ∈ box (fun i => side k (l i)) 16) :
    ∑ i, |(v i:ℝ)| * l i ≤ 1/8 := by
  have hs := scale_pos k
  have hh (i) : |(v i:ℝ)| * l i ≤ 16/scale k := by
    rw [le_div_iff₀ hs]
    linarith only [side_high k (hl.pos i),mul_le_mul_of_nonneg_right (mem.mp hv i)
      (mul_pos hs (hl.pos i)).le]
  apply (sum_le_sum (s:=univ) (fun i _ => hh i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hs,scale]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr hm]

end DA.Lattice
end FourTerm
