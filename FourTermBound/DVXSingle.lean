module

public import FourTermBound.DVXResolve
public import FourTermBound.DVDBSingle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC DI.Sample DB CZ ShiftRoth
variable {J : Box} {b κ : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- `DB.Single` for a function on the cyclic group of a box, from the
family of kinds, under explicit size conditions on the parameters. No
choice of the parameters is made here. -/
theorem single_of_sizes (hS : Sized J b κ nb) (hn : 0 < J.n) {D : ℕ} {t ε p : ℝ}
    {f : Residue J → ℝ} {M σ a bP v N : ℝ} (hM : 0 < M) (hf : Capped f M)
    (href : 0 ≤ ref ε) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ : σ * ((M + ref ε) * M) = exp (-300*a*p)) (q : ℕ) (hq : 0 < q)
    (ha : 10^6 ≤ a) (haε : 1 ≤ a*ε) (hb : floorPrice ε ≤ bP) (hv : 16*p ≤ v)
    (hcost : 4*DC.price bP v ≤ localCost D t)
    (hρ : DG.Model.sharpRank b * Mesh.slack b ≤ allowance (slots a p) p)
    (hr : 4 * DG.Model.sharpRank b / (q:ℝ) + 16/(nb:ℝ) + 16/(nb':ℝ) ≤ precision a p)
    (hmost : exp (-(b^40)/2) * (16/σ^2)^4 ≤ exp (-2*p))
    (hN : 2 * (cellSteps b:ℝ) * (2/(σ/(2*(cellSteps b:ℝ)^2))^2 *
        (2^⌊DG.Model.sharpRank b⌋₊ * ((2/(σ/(2*(cellSteps b:ℝ)^2))^2)^2 *
          (2*(q:ℝ)+1)^⌊DG.Model.sharpRank b⌋₊))) ≤ N)
    (hfam : (1 + N * ((nb:ℝ) * (nb':ℝ) * exp (cellGap b)))^(slots a p) ≤ exp (v/2))
    (hp10 : 10 ≤ DC.price bP v) (hB : 10 ≤ localCost D t/2)
    (hd : ((slots a p : ℕ):ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) +
      (Focus.height ε v)^3 ≤ localCost D t/2)
    (hk : ((slots a p : ℕ):ℝ) ≤ localCost D t/2)
    (hE : exp (4*b^185+κ) ≤ exp (localCost D t/2))
    (hL : ((slots a p : ℕ):ℝ) * exp (4*b^185+κ) + exp (2*DC.price bP v) ≤
      exp (localCost D t/2))
    (hgd : ((slots a p : ℕ):ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) +
      (Focus.height ε v)^3 + 1 ≤ fmt D (complexity t) 120 18)
    (hgk : ((slots a p : ℕ):ℝ) ≤ fmt D (complexity t) 8 1) :
    DB.Single D t ε p J f := by
  obtain ⟨S,hScard,hSmost⟩ := kinds_resolve (nb' := nb') hS hn hM
    (fun x => ⟨hf.1 x,hf.2 x⟩) href hσ0 hσ1 q hq hρ hr
  refine ⟨a,bP,v,ha,haε,hb,hv,hcost,_,inferInstance,kindFamily hS nb' S,?_,
    fun i => kind_right hS S i,
    fun i => kind_mask hS S i hp10 hB hd hk hE (by linarith only [hcost]) hL hgd hgk,?_⟩
  · have hc0 : 0 ≤ (kindFamily hS nb' S).cost :=
      sum_nonneg fun i _ => (kindFamily hS nb' S).nn i
    have hc1 := kind_cost (nb' := nb') hS S
    have hc3 : (S.card:ℝ) * ((nb:ℝ) * (nb':ℝ) * exp (cellGap b)) ≤
        N * ((nb:ℝ) * (nb':ℝ) * exp (cellGap b)) :=
      mul_le_mul_of_nonneg_right (hScard.trans hN)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (exp_pos _).le)
    have hc2 : (kindFamily hS nb' S).cost ≤
        1 + N * ((nb:ℝ) * (nb':ℝ) * exp (cellGap b)) := by
      linarith only [hc1,hc3]
    exact (pow_le_pow_left₀ hc0 hc2 _).trans hfam
  · have hm : Most (exp (-(b^40)/2) * (16/σ^2)^4)
        ((kindFamily hS nb' S).Resolves a p ε f) :=
      hSmost.weaken fun h hh χ hχ => by
        refine hh χ (hχ.imp_left fun hsig => ?_)
        rw [hσ]
        exact hsig
    exact le_trans hm hmost

end DX
end FourTerm
