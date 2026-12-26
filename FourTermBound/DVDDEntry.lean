module

public import FourTermBound.DVDDPricing
public import FourTermBound.DVDDVectors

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

lemma rescale_price (hr : 100 ≤ R) (he : 101*R ≤ B) :
    4*exp (20*(4*R)) ≤ exp B*(exp (-(10*R))*exp (-(10*R))) := by
  apply (mul_le_mul_of_nonneg_right (by linarith only [hr,add_one_le_exp R] : 4 ≤ exp R)
    (exp_pos _).le).trans
  simp only [← exp_add,exp_le_exp]
  linarith only [he]

lemma Length.precision (hn : Length s R N) (hm : Length t R M)
    (hr : 100 ≤ R) (he : 101*R ≤ B) (hs : 0 < s) (ht : 0 < t)
    (a : ℝ) (ha : (M:ℝ)*N*|a| ≤ exp (20*(4*R))) : |a| ≤ exp B*s*t := by
  apply le_of_mul_le_mul_right _ (show 0 < exp (-(10*R))*exp (-(10*R)) by positivity)
  calc
    _ ≤ |a| *((2*(N*s))*(2*(M*t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hn.large hm.large (exp_pos _).le
        (by positivity)) (abs_nonneg _)
    _ = 4*((M:ℝ)*N*|a|)*(s*t) := by ring
    _ ≤ exp B*(exp (-(10*R))*exp (-(10*R)))*(s*t) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans
        (rescale_price hr he)) (by positivity)
    _ = _ := by ring

lemma ordered_entry (hp : Polar G X Z P) (hy : Quadratic Z) (hφ : Amplitude φ R)
    (hr : 100 ≤ R) (hd : (d:ℝ) ≤ R) (hj : J.n = 32)
    (hh : exp (-R) ≤ ‖observed J φ G X c Z‖)
    (he : 101*R ≤ B) (hs : 0 < s) (ht : 0 < t)
    (hz : Tube J X (lattice h p) s) (hw : Tube J X (lattice u v) t)
    (hn : Length s R N) (hm : Length t R M) (hl : N ≤ M) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp B ∧
      ∃ k : ℤ, |P (lattice h p) (lattice u v) - k/q| ≤ exp B*s*t := by
  have ha := (total_cost hd hr).trans_le hh
  rw [← hj] at ha
  obtain ⟨x,w,hx⟩ := good_block hn.pos hφ (by positivity)
    (hz.step hw hs.le ht.le hn.pos hn.bound hm.bound) ha
  obtain ⟨q,hq,hb,k,hk⟩ := (hp.tested hy c h u p v x w).entry hn.pos
    (by linarith only [hr] : 10 ≤ 4*R) hn.long hl hx
  exact ⟨q,hq,hb.trans (exp_monotone (by linarith only [hr,he])),
    k,hn.precision hm hr he hs ht _ hk⟩

end DD
end FourTerm
