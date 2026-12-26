module

public import FourTermBound.DVDDFit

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

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {l : ℕ} {K : ℝ}

namespace Coordinates
variable (E : Coordinates J X U l K L) {C₀ : Fin l → Vec l}

variable {E}

lemma Table.term (h : E.Table P B q C₀)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hz : Tube J X z s) (hw : Tube J X w t) (i j : Fin l) :
    |P (E.col i) (E.col j)*E.read z i*E.read w j-C₀ i j*E.read z i*E.read w j| ≤
      exp B*(exp L*s)*(exp L*t) := by
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.error i j)
    (abs_nonneg _)) (abs_nonneg _)).trans
  have hh := E.scaled z s hs hz i
  have hi := E.scaled w t ht hw j
  rw [show exp B*E.size i*E.size j*|E.read z i| *|E.read w j| =
    exp B*(E.size i*|E.read z i|)*(E.size j*|E.read w j|) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (exp_pos _).le) hi
    (mul_nonneg (E.pos j).le (abs_nonneg _)) (by positivity)

lemma Table.bound (h : E.Table P B q C₀)
    (hd : (l:ℝ) ≤ L) (hz : z ∈ U) (hw : w ∈ U)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : Tube J X z s) (hy : Tube J X w t) :
    |P z w-E.fit C₀ z w| ≤ exp (B+4*L)*s*t := by
  have hl : (l:ℝ) ≤ exp L := by linarith only [hd,add_one_le_exp L]
  rw [E.expand P hz hw,fit_at,array_at]
  simp only [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => h.term hs ht hx hy i j)).trans
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  apply (mul_le_mul hl (mul_le_mul_of_nonneg_right hl (by positivity :
    0 ≤ exp B*(exp L*s)*(exp L*t))) (by positivity) (exp_pos L).le).trans
  rw [show B+4*L = B+L+L+L+L by ring]
  simp only [exp_add]
  exact le_of_eq (by ring)

theorem assemble (E : Coordinates J X U l K L) (ht : Entries J X P K B)
    (hp : Symmetric P) (hd : (l:ℝ) ≤ L)
    (hc : l*(l*B)+(L+L) ≤ C) (he : B+4*L ≤ C) :
    ∃ F q, Approximation J X U P F q C := by
  obtain ⟨q,A,h⟩ := E.common ht hp
  obtain ⟨p,hp',hq,hi⟩ := h.fit_integral
  refine ⟨E.fit A,p,h.fit_symm,hp',hq.trans (exp_monotone hc),hi,?_⟩
  intro z hz w hw s t hs ht hx hy
  exact (h.bound hd hz hw hs ht hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_monotone he) hs) ht)

end Coordinates

end DD
end FourTerm
