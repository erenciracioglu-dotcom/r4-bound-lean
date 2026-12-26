module

public import FourTermBound.DVDHCommon
public import FourTermBound.DVDHIdentity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

/-- The geometric DH input on the same paths as Exchange. The
ambient orbit is common. The exterior factors can vary with the path.
No high score on the ambient orbit or on the output maps is required. -/
def Matching (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ g : Orbit I.n A.d A.k, exp (-(b^190000)) ≤
        (rule I J.n U).prob (related A (whole J) b (logBound b) w g)

theorem Matching.exchange (dh : Matching D) : Exchange D := by
  intro I J N U b hi hd hr w A hw hf hm
  obtain ⟨g,hg⟩ := dh I J N U b hi hd hr w A hw hf hm
  exact common hr.large hr.dim (whole_slice hr.large J) hf hw.1 _ hg

lemma constant_case (hb : 100 ≤ b) (hf : Data A.F b)
    (hf' : ∀ x z, A.F.F x z = A.F.F 0 0)
    {R : Rule (DI.Sample.Path n J.n)}
    (hp : exp (-b) ≤ R.prob (observed J w b A)) :
    ∃ g : Orbit n A.d A.k, exp (-(b^190000)) ≤
      R.prob (related A (whole J) b (logBound b) w g) := by
  have hu : 1 ≤ b := by linarith only [hb]
  have ht : b ≤ b^190000 := le_self_pow₀ hu (by decide)
  refine ⟨still n (0,0),(exp_monotone (neg_le_neg ht)).trans (hp.trans (Rule.prob_mono ?_))⟩
  intro P _ hs
  obtain ⟨g,hg⟩ := hs
  apply already hb hf (by unfold logBound; positivity)
  rw [carried,whole_support]
  refine hg.trans_eq (avg.congr ?_)
  intro i _
  exact congrArg (fun t => w (site P i) * t) (hf' _ _)

end DH
end FourTerm
