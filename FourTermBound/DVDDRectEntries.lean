module

public import FourTermBound.DVDDEntry
public import FourTermBound.DVDDReduction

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

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

variable {h u : Pt J.n} {v : Pt d} {M : ℕ}

variable {R : ℝ}


namespace Rect
variable {l : ℝ}

lemma budget (hd : (d:ℝ) ≤ R) (hm : (m:ℝ) ≤ R) (hr : 100 ≤ R) :
    cost m d R (2*exp (-(10*R))) + (2:ℝ)^d*exp (-(4*R)) < exp (-R) := by
  have h₁ := lifts_price hd
  have h₂ : (m:ℝ) ≤ exp R := by linarith only [hm,add_one_le_exp R]
  have h₃ : exp R * exp R * exp (-(10*R)) ≤ exp (-(3*R)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hr]
  have h₄ : exp R * exp (-(4*R)) ≤ exp (-(3*R)) := by
    rw [← exp_add,exp_le_exp]
    linarith
  have h₅ : 9 * exp (-(3*R)) < exp (-R) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by linarith only [hr,add_one_le_exp (2*R)] : 9 < exp (2*R)) (exp_pos _))
    rw [← exp_add,exp_le_exp]
    linarith
  unfold cost
  linarith only [h₅,(mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₁ (by positivity)
    (exp_pos _).le) (exp_pos (-(10*R))).le).trans h₃,
    (mul_le_mul_of_nonneg_right h₁ (exp_pos (-(4*R))).le).trans h₄,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos R).le)
      (exp_pos (-(10*R))).le).trans h₃]

lemma ordered (hp : Polar G X Z P) (hy : Quadratic Z) (hφ : Amplitude φ R)
    (hr : 100 ≤ R) (hd : (d:ℝ) ≤ R) (hj : (J.n:ℝ) ≤ R)
    (hh : exp (-R) ≤ ‖observed J φ G X c Z‖)
    (he : 101*R ≤ B) (hs : 0 < s) (ht : 0 < t)
    (hz : Tube J X (lattice h p) s) (hw : Tube J X (lattice u v) t)
    (hn : Length s R N) (hm : Length t R M) (hl : N ≤ M) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp B ∧
      ∃ k : ℤ, |P (lattice h p) (lattice u v) - k/q| ≤ exp B*s*t := by
  have ha := (budget hd hj hr).trans_le hh
  obtain ⟨x,w,hx⟩ := good_block hn.pos hφ (by positivity)
    (hz.step hw hs.le ht.le hn.pos hn.bound hm.bound) ha
  obtain ⟨q,hq,hb,k,hk⟩ := (hp.tested hy c h u p v x w).entry hn.pos
    (by linarith only [hr] : 10 ≤ 4*R) hn.long hl hx
  exact ⟨q,hq,hb.trans (exp_monotone (by linarith only [hr,he])),
    k,hn.precision hm hr he hs ht _ hk⟩

lemma entries (hp : Polar G X Z P) (hy : Quadratic Z) (hφ : Amplitude φ R)
    (hr : 100 ≤ R) (hd : (d:ℝ) ≤ R) (hj : (J.n:ℝ) ≤ R)
    (hh : exp (-R) ≤ ‖observed J φ G X c Z‖) :
    Entries J X P (200*R) (101*R) := by
  intro x y p r s t hs ht h₁ h₂ hx hy'
  have h₀ : exp (-(200*R)) ≤ exp (-(100*R)) := exp_monotone (by linarith only [hr])
  obtain ⟨a,hu⟩ := length_exists hr hs (h₁.trans h₀)
  obtain ⟨v,hv⟩ := length_exists hr ht (h₂.trans h₀)
  rcases le_total a v with hl|hl
  · exact ordered hp hy hφ hr hd hj hh le_rfl hs ht hx hy' hu hv hl
  rw [hp.symm (lattice x p) (lattice y r)]
  simp_rw [mul_right_comm (exp (101*R)) s t]
  exact ordered hp hy hφ hr hd hj hh le_rfl ht hs hy' hx hv hu hl

end Rect
end DD
end FourTerm
