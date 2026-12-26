module

public import FourTermBound.DVDDTestPhase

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

lemma weigh_swap {α : Type} (s : Finset α) (φ : Vec d → ℂ) (x : Vec d)
    (ω : α → Pt d → ℂ) :
    cavg s (fun i => weigh φ x (ω i)) =
      weigh φ x (fun q => cavg s (fun i => ω i q)) := by
  simp only [weigh,cavg,div_eq_mul_inv]
  rw [sum_comm]
  simp only [mul_sum,sum_mul,mul_assoc]

lemma weigh_bound (hφ : Amplitude φ L) (x : Vec d) {ω : Pt d → ℂ}
    (hw : ∀ q, ‖ω q‖ ≤ r) : ‖weigh φ x ω‖ ≤ (2:ℝ)^d*r := by
  apply (norm_sum_le _ _).trans
  have he : (∑ _q ∈ lifts x, r) = (2:ℝ)^d*r := by simp [lifts_card]
  rw [← he]
  refine sum_le_sum fun q _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hφ.cap _)).trans (hw q)

def collection (J : Box) (φ : Vec d → ℂ) (G : Law d 1) (X : Line J.n d)
    (c : Vec d) (Z : Pt J.n → ℝ) (hp : 0 < N) (M : ℕ)
    (h u : Pt J.n) (p v : Pt d) :=
  cavg (strip N hp).sites fun i => cavg (band M) fun j =>
    cavg J.sites (frozen φ G X c Z (step h u i j) (step p v i j))

lemma collection_eq (hp : 0 < N) :
    collection J φ G X c Z hp M h u p v =
    cavg J.sites (fun x => weigh φ (X x+c)
      (fun q => block hp M (tested G X c Z h u p v x q))) := by
  unfold collection
  simp_rw [cavg.comm (band M) J.sites]
  rw [cavg.comm]
  apply cavg.congr
  intro x _
  simp only [frozen]
  simp_rw [weigh_swap]
  rfl

def observed (J : Box) (φ : Vec d → ℂ) (G : Law d 1) (X : Line J.n d)
    (c : Vec d) (Z : Pt J.n → ℝ) :=
  cavg J.sites (fun x => reading φ G (X x+c) (Z x))

lemma collection_dist (hp : 0 < N) (hφ : Amplitude φ L) (hr : 0 ≤ r)
    (hm : ∀ i ∈ (strip N hp).sites, ∀ j ∈ band M,
      Tube J X (lattice (step h u i j) (step p v i j)) r) :
    ‖observed J φ G X c Z - collection J φ G X c Z hp M h u p v‖ ≤ cost J.n d L r := by
  have hs : (strip N hp).sites.Nonempty := ⟨_,(strip N hp).origin⟩
  have hu : (band M).Nonempty := ⟨0,by simp [band]⟩
  unfold collection
  nth_rw 1 [← cavg.const hs (observed J φ G X c Z)]
  refine cavg.dist hs fun i hi => ?_
  nth_rw 1 [← cavg.const hu (observed J φ G X c Z)]
  exact cavg.dist hu fun j hj => freeze hφ _ _ _ hr (hm i hi j hj)

lemma good_block (hp : 0 < N) (hφ : Amplitude φ L) (hr : 0 ≤ r)
    (hm : ∀ i ∈ (strip N hp).sites, ∀ j ∈ band M,
      Tube J X (lattice (step h u i j) (step p v i j)) r)
    (hh : cost J.n d L r + (2:ℝ)^d * s < ‖observed J φ G X c Z‖) :
    ∃ x q, s ≤ ‖block hp M (tested G X c Z h u p v x q)‖ := by
  by_contra! bad
  apply hh.not_ge
  apply (norm_le_norm_sub_add _ (collection J φ G X c Z hp M h u p v)).trans
  apply add_le_add (collection_dist hp hφ hr hm)
  rw [collection_eq]
  exact cavg.norm_le ⟨_,J.origin⟩ fun x _ => weigh_bound hφ _ (fun q => (bad x q).le)

end DD
end FourTerm
