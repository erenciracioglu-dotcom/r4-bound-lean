module

public import FourTermBound.DVReflectedRows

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open Cluster

variable {P : DI.Sample.Path n J.n} {g : Orbit n A.d A.k}

lemma available_direct (hb : 100 ≤ b) (hf : Data A.F b) (hL : 0 ≤ L)
    (hs : exp (-b) ≤ carried A g (whole J) w P) :
    available J b L A w (reflection A.F.G g) P :=
  ⟨pull g P,Signal.decomposition hb hf,hs,⟨reflected g _ P hL⟩⟩

theorem common_direct (hb : 100 ≤ b) (hf : Data A.F b)
    (R : Rule (DI.Sample.Path n J.n))
    (hs : exp (-b) ≤ R.prob (carried A g (whole J) w · ≥ exp (-b))) :
    ∃ (f : ℕ) (C : Cluster n A.d A.k f), (f:ℝ) ≤ b^400 ∧
      C.Valid A.F.G (commonCost b) ∧
      exp (-(commonCost b)) ≤ R.prob (available J b (commonCost b) A w C) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hx : b ≤ commonCost b := le_self_pow₀ hp (by decide)
  have h₀ : 3*b ≤ commonCost b := by
    apply le_trans _ (pow_le_pow_right₀ hp (by decide : 2 ≤ 3600))
    nlinarith only [hb]
  exact ⟨A.d,reflection A.F.G g,hf.horiz.trans (le_self_pow₀ hp (by decide)),
    reflection_valid _ hf h₀,(exp_monotone (neg_le_neg hx)).trans
      (hs.trans (Rule.prob_mono fun _ _ h => available_direct hb hf
        (by linarith only [hx,hb]) h))⟩

end DH
end FourTerm
