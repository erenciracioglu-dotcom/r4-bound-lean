module

public import FourTermBound.DVDDShear
public import FourTermBound.DVDDProductDet
public import FourTermBound.DVDDDenominator
public import FourTermBound.DVDDTube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

def scale (J : Box) (d : ℕ) := Fin.append (fun i => (J.H i:ℝ)) (fun _ : Fin d => (1:ℝ))

lemma scale_prod (J : Box) (d : ℕ) : ∏ j, scale J d j = (J.sites.card:ℝ) := by
  simp [scale,Fin.prod_univ_add,J.card]

def charge (J : Box) (d : ℕ) (ω : Vec (J.n+d)) :=
  ((J.n+d).factorial:ℝ)*((∏ i, ω i)*(J.sites.card:ℝ))

lemma bound (h : ∀ i, Tube J X (W i) (ω i)) : |vol W| ≤ charge J d ω := by
  rw [← preserve W X,vol,charge,← scale_prod J d]
  apply product_bound
  intro i j
  rw [row_at,Function.comp_apply]
  cases j using Fin.addCases with
  | left j =>
    rw [left,scale,Fin.append_left]
    exact (h i).horiz j
  | right j =>
    rw [right,scale,Fin.append_right,mul_one]
    unfold shear
    simp only [Pi.sub_apply]
    rw [abs_sub_comm]
    exact (h i).vert j

lemma charge_update (ω : Vec (J.n+d)) (i) (s : ℝ) :
    ω i * charge J d (Function.update ω i s) = charge J d ω * s := by
  rw [charge,charge,prod_update_of_mem (mem_univ i)]
  have he := prod_update_of_mem (mem_univ i) ω (ω i)
  rw [Function.update_eq_self] at he
  rw [he]
  ring

theorem co_bound (h : ∀ i, Tube J X (W i) (ω i)) (hp : 0 < ω i)
    (hz : Tube J X v s) : ω i * |co W v i| ≤ charge J d ω*s := by
  rw [co_at,← charge_update]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply bound (X:=X)
  intro j
  rw [Function.update_apply,Function.update_apply]
  split
  · exact hz
  exact h j

lemma read_bound (h : ∀ i, Tube J X (W i) (ω i)) (hp : 0 < ω i)
    (hw : Whole W) (hv : vol W ≠ 0) (hz : Tube J X v s) :
    ω i * |coordinates W v i| ≤ charge J d ω*s := by
  rw [coordinates_at,abs_div]
  exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (hw.large hv))
    hp.le).trans (co_bound h hp hz)

end Volume

end DD
end FourTerm
