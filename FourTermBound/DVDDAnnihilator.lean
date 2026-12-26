module

public import FourTermBound.DVDDCompleted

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

variable {S : Finset (Fin (J.n+d))} {K : ℝ}

namespace Completed
variable (h : Completed J X W ω S K L)
include h

lemma vertical_denom :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (L+L) ∧
      ∀ j : Fin d, ∃ z, (q:ℝ) • discard W S (unit J.n j) = asReal z := by
  obtain ⟨a,ha,hc,he⟩ := h.denom
  refine ⟨a,ha,hc,fun j => ?_⟩
  simpa only [unit,vertical,lattice,asReal_zero] using he 0 (axis j)

lemma vertical_size (j : Fin d) :
    Bounded (discard W S (unit J.n j)) (exp (L+L)) := h.discarded (unit_tube _)

theorem equations :
    ∃ R : Finset (Pt d), (∀ p ∈ R, smallRow p (exp ((L+L)+(L+L)))) ∧
      ∀ y, y ∈ Signal.nullspace R ↔ vertical J.n y ∈ plane W S := by
  obtain ⟨a,ha,hb,he⟩ := h.vertical_denom
  choose z hz using he
  let p (i : Fin d) (j : Fin d) := z j i
  have hi (i j) : (p i j:ℝ) = a * discard W S (unit J.n j) i := (congrFun (hz j) i).symm
  have hh (i : Fin d) (y : Vec d) :
      rowValue (p i) y = a * discard W S (vertical J.n y) i := by
    have ht := Phase.apply_linear ((discard W S).comp
      (LinearMap.inr ℝ (Vec J.n) (Vec d))) y i
    change discard W S (vertical J.n y) i =
      ∑ j, y j * discard W S (vertical J.n (Pi.single j 1)) i at ht
    rw [ht,rowValue,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hi,unit,axis_real]
    ring
  refine ⟨univ.image p,?_,fun y => ?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    intro j
    rw [hi,abs_mul,Nat.abs_cast,exp_add]
    exact mul_le_mul hb (h.vertical_size j i) (abs_nonneg _) (exp_pos _).le
  rw [plane_iff h.family.nonzero _ (fun _ hi => h.vertical_rows hi)]
  have hp : (a:ℝ) ≠ 0 := by positivity
  change (∀ r ∈ univ.image p, rowValue r y = 0) ↔ _
  simp only [forall_mem_image,mem_univ,forall_const,hh,mul_eq_zero,or_iff_right hp]
  exact ⟨fun e => funext e,fun e i => congrFun e i⟩

end Completed

end Volume

end DD
end FourTerm
