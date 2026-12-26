module

public import FourTermBound.DVIntegralAction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace Phase
variable {m n d k p q t : ℕ} {G : Law d k} {x y x' y' : Pt d} {z w : Pt k}

variable {H : AddSubgroup (Vec k)} (A : Signal.Insertion G H m)

variable {J : Box} {L : ℝ} {g : Fin m → Pt J.n → ℝ}
  (P : ∀ j, Parts J L (g j)) (S : DK.Frame m) (C : IntegralAction A)
  (U : Pt J.n → Pt d) (V : Pt J.n → Pt k)

def rightX (q : ℕ) (x : Pt J.n) :=
  merge (denom P S) q (C.X (num P S x)) (U x)

def rightZ (q : ℕ) (x : Pt J.n) :=
  merge (denom P S) q (C.Z (num P S x)) (V x) + intCross G (C.X (num P S x)) (U x)

lemma right_eval (hq : 0 < q) (x : Pt J.n) :
    G.prod (A.J (fastLift P S x)) (DQ.pair q (U x) (V x)) =
      DQ.pair (denom P S*q) (rightX A P S C U q x) (rightZ A P S C U V q x) := by
  rw [at_denominator,C.value]
  exact product_at G (positive P S) hq _ _ _ _

lemma right_mod {x y : Pt J.n} (q : ℕ) (h : Matches t x y)
    (hUV : Matches t x y → Matches t (U x) (U y) ∧ Matches t (V x) (V y)) :
    Matches t (rightX A P S C U q x) (rightX A P S C U q y) ∧
    Matches t (rightZ A P S C U V q x) (rightZ A P S C U V q y) := by
  obtain ⟨hu,hv⟩ := hUV h
  have hx := respects C.X (num_mod P S h)
  have hz := respects C.Z (num_mod P S h)
  exact ⟨merge_mod _ _ hx hu,(merge_mod _ _ hz hv).add (cross_mod G hx hu)⟩

end Phase
end FourTerm
