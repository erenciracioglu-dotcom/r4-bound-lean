module

public import FourTermBound.DVDDTarget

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

variable {ω : Pt d → ℂ} {p : Pt d}

def weigh (φ : Vec d → ℂ) (x : Vec d) (ω : Pt d → ℂ) :=
  ∑ p ∈ lifts x, φ (x-asReal p) * ω p

lemma extend_sum (h : Amplitude φ L) (ω : Pt d → ℂ) {s : Finset (Pt d)}
    (hs : lifts x ⊆ s) : weigh φ x ω = ∑ p ∈ s, φ (x-asReal p)*ω p := by
  refine sum_subset hs fun p _ hp => ?_
  have hz : φ (x-asReal p) = 0 := by
    by_contra hh
    exact hp (in_lifts (h.support _ hh))
  rw [hz,zero_mul]

lemma Amplitude.distance (h : Amplitude φ L) (hw : ∀ p, ‖ω p‖ ≤ 1)
    (hr : 0 ≤ r) (he : Bounded (x-y) r) :
    ‖weigh φ x ω - weigh φ y ω‖ ≤ ((2:ℝ)^d+(2:ℝ)^d)*(exp L*r) := by
  let s := lifts x ∪ lifts y
  rw [extend_sum h _ (subset_union_left (s₁:=lifts x) (s₂:=lifts y)),
    extend_sum h _ (subset_union_right (s₁:=lifts x) (s₂:=lifts y)),← sum_sub_distrib]
  have ht : (s.card:ℝ) ≤ (2:ℝ)^d+2^d := by
    have hh := card_union_le (lifts x) (lifts y)
    rw [lifts_card,lifts_card] at hh
    exact_mod_cast hh
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ exp L*r))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  rw [← sub_mul,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (hw p)).trans
  exact h.lip _ _ _ hr (by rw [sub_sub_sub_cancel_right]; exact he)

lemma Amplitude.cap_reading (h : Amplitude φ L) (G : Law d 1) (x : Vec d) (z : ℝ) :
    ‖reading φ G x z‖ ≤ (2:ℝ)^d := by
  apply (norm_sum_le _ _).trans
  have hp : (∑ _p ∈ lifts x, (1:ℝ)) = (2:ℝ)^d := by simp [lifts_card]
  rw [← hp]
  apply sum_le_sum
  intro p _
  rw [norm_mul,wave.norm,mul_one]
  exact h.cap _

lemma adjacent_add {x : ℝ} {a : ℤ} (h : a ∈ adjacent x) (b : ℤ) :
    a+b ∈ adjacent (x+b) := by
  simp only [adjacent,mem_insert,mem_singleton,Int.floor_add_intCast] at h ⊢
  omega

lemma lift_add (hp : p ∈ lifts x) (q : Pt d) : p+q ∈ lifts (x+asReal q) :=
  Fintype.mem_piFinset.mpr fun i => adjacent_add (Fintype.mem_piFinset.mp hp i) (q i)

lemma read_change (φ : Vec d → ℂ) (G : Law d 1) (x : Vec d) (p : Pt d) (z : ℝ) :
    reading φ G x z = weigh φ (x-asReal p)
      (fun q => wave (z-G.cross x (asReal (q+p)) 0)) := by
  symm
  refine sum_bij (fun q _ => q+p) (fun q hq => ?_) (fun _ _ _ _ he => add_right_cancel he)
    (fun q hq => ?_) (fun q _ => ?_)
  · simpa only [sub_add_cancel] using lift_add hq p
  · refine ⟨q-p,?_,sub_add_cancel _ _⟩
    have he : asReal (-p) = -asReal p := funext fun _ => Int.cast_neg _
    simpa only [sub_eq_add_neg,he] using lift_add hq (-p)
  have he : asReal (q+p) = asReal q+asReal p := funext fun _ => Int.cast_add _ _
  simp only [he,sub_sub,add_comm (asReal p)]

end DD
end FourTerm
