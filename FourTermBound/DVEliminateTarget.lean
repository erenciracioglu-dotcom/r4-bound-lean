module

public import FourTermBound.DVRowSection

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


structure Clearing (T : Vec f →ₗ[ℝ] Vec d) (B : ℝ) where
  q : ℕ
  positive : 0 < q
  denom : (q:ℝ) ≤ exp B
  columns : Fin f → Pt d
  value : ∀ i, (q:ℝ) • T (asReal (axis i)) = asReal (columns i)

namespace Clearing
variable (Q : Clearing T B)

lemma exists_of_low (h : LowMap B T) : Nonempty (Clearing T B) := by
  obtain ⟨q,hq,hd,h⟩ := h.multiples
  choose Z hZ using h
  exact ⟨⟨q,hq,hd,fun j => Z (axis j),fun j => hZ _⟩⟩

def reduce (p : Eqn d f) (j : Fin f) : ℤ :=
  (∑ i, p.1 i * Q.columns j i) + Q.q * p.2 j

lemma real_axis (j : Fin f) : asReal (axis j) = Pi.single j 1 := by
  funext i
  simp [asReal,axis,Pi.single_apply]

lemma at_axis (p : Eqn d f) (j : Fin f) :
    (Q.reduce p j:ℝ) =
      Q.q * (rowValue p.1 (T (Pi.single j 1)) + (p.2 j:ℝ)) := by
  have h : (Q.reduce p j:ℝ) =
      rowValue p.1 (asReal (Q.columns j)) + Q.q*(p.2 j:ℝ) := by
    simp [reduce,rowValue,asReal]
  rw [h,← Q.value,real_axis]
  simp only [rowValue,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  exact congrArg (· + (Q.q:ℝ)*p.2 j) (sum_congr rfl fun _ _ => by ring)

lemma projects (p : Eqn d f) (x : Vec f) :
    rowValue (Q.reduce p) x = Q.q * (rowValue p.1 (T x) + rowValue p.2 x) := by
  change (∑ j, (Q.reduce p j:ℝ)*x j) = _
  simp_rw [Q.at_axis]
  have he : rowValue p.1 (T x) = ∑ j, rowValue p.1 (T (Pi.single j 1)) * x j := by
    change (∑ i, (p.1 i:ℝ) * T x i) = _
    simp_rw [Phase.apply_linear T x]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [rowValue,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,show rowValue p.2 x = ∑ j, (p.2 j:ℝ)*x j from rfl,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Clearing

end DH
end FourTerm
