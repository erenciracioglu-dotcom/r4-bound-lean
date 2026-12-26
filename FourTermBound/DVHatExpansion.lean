module

public import FourTermBound.DVHatScores
public import FourTermBound.DVBeforeDO

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

variable {Q : ℕ} {x y : Pt I.n} {h : ℝ} {e : Assign A j q}

variable {M : ℕ}
variable {X Y : Table I.n j} {W : Table I.n j → ℂ}

variable {Φ : Table A.total j → A.Coeff → ℝ} {L : LongTable A j} {m₀ : Assign A j (modulus L)}

include call in
lemma node_mass [NeZero q] (hb : B p ≤ b) (hW : SmoothWeight A b q W)
    (hp : (factors A V e b).Priced b) :
    ∑ n ∈ nodes A V e b, ‖weightAt A V e b W n‖ ≤ exp (b^58) := by
  simp only [nodes,weightAt,sum_product,norm_mul,← mul_sum,← sum_mul]
  have hl := A.big.trans hb
  apply (mul_le_mul (coarse_sum call hp.order hb hW) hp.mass
    (sum_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add]
  have h₁ : 1 ≤ b := by linarith
  exact exp_monotone (by
    linarith only [power_step hl (by decide : 49 < 58),pow_le_pow_right₀ h₁ (by decide : 22 ≤ 49),
      one_le_pow₀ h₁ (n:=22)])

lemma index_nodes {α β : Type} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (∑ i, f (s.equivFin.symm i).val) = ∑ x ∈ s, f x := by
  apply sum_bij (fun i _ => (s.equivFin.symm i).val)
  · exact fun i _ => (s.equivFin.symm i).property
  · exact fun _ _ _ _ he => s.equivFin.symm.injective (Subtype.ext he)
  · exact fun x hx => ⟨s.equivFin ⟨x,hx⟩,mem_univ _,by simp⟩
  intros
  rfl

/-- The remaining averaged formula for this residue assignment,
with the actual probability retained exactly. -/
def HasWeight (call : Call p C δ w t I f U) (V : Progressions A.total)
    (b : ℝ) (Φ : Table A.total j → A.Coeff → ℝ) (L : LongTable A j)
    (m : Assign A j (modulus L)) :=
  ∃ W, SmoothWeight A b (modulus L) W ∧
    ∀ g : Face j → Pt I.n → ℂ, (∀ s y, ‖g s y‖ ≤ 1) →
      ‖assigned call V g Φ L m - spatialModel A V m W g‖ ≤ exp (-(b^13))

theorem expand_weight (hb : B p ≤ b) (H : DualBounds A b)
    (hj : j ≤ 3) (hv : DI.Slice b A.box V) (hq : 0 < modulus L)
    (hw : HasWeight call V b Φ L m₀) : Expansion call V b Φ L m₀ := by
  let : NeZero (modulus L) := ⟨hq.ne'⟩
  obtain ⟨W,hW,he⟩ := hw
  have hp := factor_price call hj hv hb m₀
  let s := nodes A V m₀ b
  let z := weightAt A V m₀ b W
  let τ := twistAt A V m₀ b
  refine ⟨s.card,fun i => z (s.equivFin.symm i).val,
    fun i => τ (s.equivFin.symm i).val,?_,?_,?_⟩
  · rw [index_nodes s (fun n => ‖z n‖)]
    exact node_mass call hb hW hp
  · intro i k
    obtain ⟨hv',hu⟩ := mem_product.mp (s.equivFin.symm i).property
    exact twist_term call hb H hW hv' hp hu k
  intro g hg
  rw [index_nodes s (fun n => z n * spatialScore I g (τ n))]
  rw [← dist_eq_norm]
  apply (dist_triangle _ (spatialModel A V m₀ W g) _).trans
  rw [dist_eq_norm,dist_eq_norm]
  exact ((add_le_add (he g hg) (model_error call hb H hW hp hg)).trans
      (two_errors hp.low (by decide : 0 < 8) (by decide : 8 < 13)))

end LiftLaw
end DN
end FourTerm
