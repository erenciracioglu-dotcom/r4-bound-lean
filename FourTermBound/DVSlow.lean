module

public import FourTermBound.DVUpper

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Smoothing
variable {n : ℕ} {I : Box} {x y : Pt I.n} {R ε : ℝ}

def intval (A : Fin n → Pt n) (x : Pt n) : ℤ :=
  ∑ i, ∑ j, A i j * x i * x j

lemma raw_shift (A : Fin n → Pt n) {x y : Pt n} {g : ℕ} (h : Matches g x y) :
    (g:ℤ) ∣ intval A x - intval A y := by
  rw [intval,intval,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [show A i j*x i*x j - A i j*y i*y j =
    A i j * ((x i-y i)*x j + y i*(x j-y j)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (h i) _)
    (dvd_mul_of_dvd_right (h j) _)) _

def remainder (Q : Quad n) (q : ℕ) (A : Fin n → Pt n) (i j : Fin n) :=
  upper Q i j - (A i j:ℝ)/q

lemma full_eval (Q : Quad n) (x : Pt n) (q : ℕ) (A : Fin n → Pt n) :
    Q.eval x = Q.c + linearForm Q.l x + (intval A x:ℝ)/q + eval₂ (remainder Q q A) x := by
  rw [upper_eval]
  simp only [intval,Int.cast_sum,Int.cast_mul,remainder,eval₂,div_eq_mul_inv,sum_mul,
    sub_mul,sum_sub_distrib]
  have he : (∑ i, ∑ j, (A i j:ℝ)*x i*x j*(q:ℝ)⁻¹) =
      ∑ i, ∑ j, (A i j:ℝ)*(q:ℝ)⁻¹*x i*x j := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  ring

lemma site_bound (hx : x ∈ I.sites) (i : Fin I.n) : |(x i:ℝ)| ≤ I.H i := by
  obtain ⟨h₁,h₂⟩ := (I.mem _).mp hx i
  rw [abs_of_nonneg (by exact_mod_cast h₁)]
  exact_mod_cast h₂.le

lemma quad_variation (hx : x ∈ I.sites) (hy : y ∈ I.sites)
    (hd : ∀ i, |(x i:ℝ)-y i| ≤ ε*I.H i) (i j : Fin I.n) :
    |(x i:ℝ)*x j - y i*y j| ≤ 2*ε*(I.H i*(I.H j:ℝ)) := by
  rw [show (x i:ℝ)*x j - y i*y j = (x i-y i:ℝ)*x j + y i*(x j-y j:ℝ) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul (hd i) (site_bound hx j) (abs_nonneg _)
    ((abs_nonneg _).trans (hd i))) (mul_le_mul (site_bound hy i) (hd j)
    (abs_nonneg _) (Nat.cast_nonneg _)))
  exact le_of_eq (by ring)

lemma slow_change {F : Fin I.n → Fin I.n → ℝ}
    (hf : ∀ i j, |F i j| ≤ R/((I.H i:ℝ)*I.H j))
    (hx : x ∈ I.sites) (hy : y ∈ I.sites)
    (hd : ∀ i, |(x i:ℝ)-y i| ≤ ε*I.H i) :
    |eval₂ F x - eval₂ F y| ≤ (I.n:ℝ)^2 * (2*ε*R) := by
  have he (i j : Fin I.n) :
      |F i j*x i*x j - F i j*y i*y j| ≤ 2*ε*R := by
    rw [mul_assoc,mul_assoc,← mul_sub,abs_mul]
    apply le_trans (mul_le_mul (hf i j) (quad_variation hx hy hd i j)
      (abs_nonneg _) ((abs_nonneg _).trans (hf i j)))
    have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
    have hj : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
    exact le_of_eq (by field_simp)
  simp only [eval₂,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have h (i : Fin I.n) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) (fun j _ => he i j))
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sq,mul_assoc] using
    (sum_le_sum (s:=univ) (fun i _ => h i))

end DK
end FourTerm
