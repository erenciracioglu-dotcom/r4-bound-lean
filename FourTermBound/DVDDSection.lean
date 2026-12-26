module

public import FourTermBound.DVDDRestriction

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

/-- The two distinct sections of the second short span. -/
structure Sections (J : Box) (X : Line J.n d) (U : Submodule ℝ (Twin J.n d)) (L : ℝ) where
  A : Line J.n d
  S : Line J.n d
  rat : RationalAt L A
  near : Slow J L (X-S : Line J.n d)
  first : ∀ y, graph A y ∈ U
  second : ∀ y, graph S y ∈ U
  R : Finset (Pt d)
  low : ∀ p ∈ R, smallRow p (exp L)
  plane : ∀ v, v ∈ Signal.nullspace R ↔ vertical J.n v ∈ U

theorem Sections.factor (E : Sections J X U L) (hr : Restricted G F U)
    (hs : Symmetric F) (hint : Integral q F) (hq : 0 < q) (hB : (q:ℝ) ≤ exp B)
    (hz : Quadratic Z) (hc : L ≤ C) (hd : B+(L+L)+1 ≤ C)
    (he : Slow J C (error G F X E.S Z)) :
    Nonempty (Output J G X Z C) := by
  refine ⟨⟨E.R,fun p hp i => (E.low p hp i).trans (exp_monotone hc),
    fun _ _ hx hy => hr.iso hs ((E.plane _).mp hx) ((E.plane _).mp hy),
    X-E.S,E.A,E.near.raise hc,E.rat.raise hc,?_,error G F X E.S Z,
    Bi.half F (graph E.A),he,(hint.diagonal hq hB E.rat).raise hd,
    error_pure _ _ _ _ hz,Bi.pure_half _ _,
    fun y => hr.residual hs X Z y (E.second y) (E.first y)⟩⟩
  intro y
  rw [E.plane,AddMonoidHom.sub_apply,sub_sub_cancel,← graph_diff]
  exact U.sub_mem (E.second _) (E.first _)

end DD
end FourTerm
