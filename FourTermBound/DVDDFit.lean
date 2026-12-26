module

public import FourTermBound.DVDDTable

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

lemma Table.fit_symm (h : E.Table P B q C₀) : Symmetric (E.fit C₀) := by
  intro z w
  rw [fit_at,fit_at,array_at,array_at,sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [h.symm i j]
  ring

lemma Table.array_integral (h : E.Table P B q C₀) (x y : Pt l) :
    ∃ k : ℤ, (q:ℝ) * array C₀ (asReal x) (asReal y) = k := by
  choose C hc using h.integer
  refine ⟨∑ i, ∑ j, C i j*x i*y j,?_⟩
  simp only [Int.cast_sum,Int.cast_mul,← hc,array_at,asReal,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Table.fit_integral (h : E.Table P B q C₀) :
    ∃ p : ℕ, 0 < p ∧ (p:ℝ) ≤ exp (l*(l*B)+(L+L)) ∧ Integral p (E.fit C₀) := by
  obtain ⟨a,ha,hb,he⟩ := E.denom
  refine ⟨q*(a*a),Nat.mul_pos h.pos (Nat.mul_pos ha ha),denom_prod h.cost (denom_prod hb hb),
    fun x y p r => ?_⟩
  obtain ⟨v,hv⟩ := he x p
  obtain ⟨w,hw⟩ := he y r
  obtain ⟨k,hk⟩ := h.array_integral v w
  simp only [← hv,← hw,map_smul,LinearMap.smul_apply,smul_eq_mul] at hk
  refine ⟨k,?_⟩
  rw [fit_at,← hk]
  push_cast
  ring

end Coordinates

end DD
end FourTerm
