module

public import FourTermBound.DVDHPairInput
public import FourTermBound.DVPairedDiagonal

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


open DK
variable {R : System d f}

open Pairs
variable {g : Orbit n A.d A.k}

lemma direct_pairs (g : Orbit n d k) (P : DI.Sample.Path n J.n) (hL : 0 ≤ L) :
    (reflectedPairs G g).Matched G H₀ J L P (pull g P) := by
  refine ⟨fun z hz => ?_,fun i _ => ?_⟩
  · rw [full_zero hz]
    exact H₀.zero_mem
  let Z : DivisionPair J d d L := ⟨0,0,0,0,zero_slow,zero_rat hL,zero_slow,zero_rat hL⟩
  refine ⟨Z,fun y => ?_,0,0,zero_slow,zero_rat hL,pure_zero,pure_zero,fun y => ?_⟩
  · apply (diagonal_zero _ _).mpr
    simp only [Z,reflectedPairs,Pairs.onSlope,AddMonoidHom.zero_apply,sub_zero,
      AddMonoidHom.comp_apply]
    exact congrArg Prod.fst (principal.pull g P y)
  simp only [Z,DivisionPair.left,DivisionPair.right,reflectedPairs,
    AddMonoidHom.zero_apply,pairCorrection,no_correction,Function.comp_apply,
    principal.pull,rows_identity,Pi.zero_apply,zero_sub,add_neg_cancel,add_zero,sub_zero]

lemma paired_direct (hb : 100 ≤ b) (hf : Data A.F b) (hL : 0 ≤ L)
    (hs : exp (-b) ≤ carried A g (whole J) w P) :
    paired J b L A w (reflectedPairs A.F.G g) P :=
  ⟨pull g P,Signal.decomposition hb hf,hs,direct_pairs g P hL⟩

theorem pair_direct (hb : 100 ≤ b) (hf : Data A.F b)
    (R₀ : Rule (DI.Sample.Path n J.n))
    (hs : exp (-b) ≤ R₀.prob (carried A g (whole J) w · ≥ exp (-b))) :
    ∃ (f : ℕ) (Q : Pairs n A.d A.k f), (f:ℝ) ≤ b^400 ∧
      Q.Valid A.F.G (pairCost b) ∧
      exp (-(pairCost b)) ≤ R₀.prob (paired J b (pairCost b) A w Q) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have hx : b ≤ pairCost b := le_self_pow₀ hp (by decide)
  have h₀ : 3*b ≤ pairCost b := by
    apply le_trans _ (pow_le_pow_right₀ hp (by decide : 2 ≤ 2200))
    nlinarith only [hb]
  exact ⟨A.d,reflectedPairs A.F.G g,hf.horiz.trans (le_self_pow₀ hp (by decide)),
    reflected_valid _ hf h₀,(exp_monotone (neg_le_neg hx)).trans
      (hs.trans (Rule.prob_mono fun _ _ h => paired_direct hb hf
        (by linarith only [hx,hb]) h))⟩

end DH
end FourTerm
