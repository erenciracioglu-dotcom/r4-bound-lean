module

public import FourTermBound.DVCXPartPrice
public import FourTermBound.DVCXAppliedParts
public import FourTermBound.DVCXDw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

variable {i : Fin a} {z u : ℝ}

theorem weights : Weighted := by
  intro X hx a b m _ hd hm P Q hg i F hf hc
  have hu := u_pos X
  obtain ⟨z,hz,he⟩ := uniform_z P Q i hf hu
  obtain ⟨S⟩ := residual_exists P Q i hz
  refine ⟨S.weight (uScale X),S.weight_cont hu,S.weight_le hu,?_,?_⟩
  · exact (angles_loss S.w_ratio hu (exp_pos _).le S.w_sq S.q_nonneg S.q_cont
      (S.lower hg)).trans (price_loss hx hm (var_count hx hd i) hu)
  intro t ht
  exact (S.weighted_integral hf hc hu (he t ht)).trans
    (price_parts hx hm (var_count hx hd i) hu (u_le X))

/-- Simultaneous small shifts at the scale used in DT, uniform over
all the additional quadratic measurements. -/
theorem translation : Translation := weights.translation

end CX
end FourTerm
