module

public import FourTermBound.DVFreezeDenom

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

variable {L B : ℝ} {g : Orbit n A.d A.k} {K₀ : Vec A.d →ₗ[ℝ] Vec A.d}
  {P : DI.Sample.Path n J.n} {R : Rule (DI.Sample.Path n J.n)}

def topCost (b : ℝ) := b^7100

lemma top_room (hb : 100 ≤ b) : b ≤ topCost b ∧ 8*topCost b ≤ firstCost b := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hu : b ≤ topCost b := le_self_pow₀ hp (by decide)
  have ht : topCost b ≤ b*topCost b := le_mul_of_one_le_left (by linarith only [hu,hb]) hp
  have he : 10000*(b*topCost b) ≤ firstCost b :=
    factor_cost (i:=7100) (j:=7500) hb (by decide)
  exact ⟨hu,by linarith only [hb,hu,ht,he]⟩

/-- The output needed from DH through (6). The representatives
of the error orbits need only the stated bounds on their values. -/
def PrincipalInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (g : Orbit I.n A.d A.k) (K₀ : Vec A.d →ₗ[ℝ] Vec A.d),
        g.X 0 = 0 ∧ Param K₀ (topCost b) ∧
        exp (-(topCost b)) ≤ (rule I J.n U).prob (hasTop J b (topCost b) A w g K₀)

theorem PrincipalInput.initial (h : PrincipalInput D) : Initial D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨g,K₀,h₀,hk,hs⟩ := h I J N U b hi hd hr w A hw hf hp
  obtain ⟨hl,hB⟩ := top_room hr.large
  obtain ⟨q,hq⟩ := fixed_denom hr.large hf hl hB hk h₀ hs
  refine ⟨A.d+A.k,g,expand A.k q K₀,?_,hq⟩
  rw [Nat.cast_add]
  linarith only [hf.horiz,hf.central]

end DH
end FourTerm
