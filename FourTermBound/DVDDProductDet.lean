module

public import FourTermBound.DVDDVolume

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

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

lemma term_bound {A : Matrix (Fin n) (Fin n) ℝ} {u v : Vec n}
    (h : ∀ i j, |A i j| ≤ u i * v j) (σ : Equiv.Perm (Fin n)) :
    |((↑(Equiv.Perm.sign σ):ℤ):ℝ) * ∏ i, A (σ i) i| ≤
      (∏ i, u i)*(∏ j, v j) := by
  have he : |((↑(Equiv.Perm.sign σ):ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [abs_mul,he,one_mul,abs_prod]
  apply (prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg (A (σ i) i))
    (fun i _ => h (σ i) i)).trans
  rw [prod_mul_distrib,Equiv.prod_comp]

lemma product_bound {A : Matrix (Fin n) (Fin n) ℝ} {u v : Vec n}
    (h : ∀ i j, |A i j| ≤ u i * v j) :
    |A.det| ≤ (n.factorial:ℝ)*((∏ i, u i)*(∏ j, v j)) := by
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun σ _ => term_bound h σ)

end Volume

end DD
end FourTerm
