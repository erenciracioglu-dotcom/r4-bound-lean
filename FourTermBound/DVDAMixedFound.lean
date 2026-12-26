module

public import FourTermBound.DVDAReadout
public import FourTermBound.DVDAMixedCost
public import FourTermBound.DVProgRecovery

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open scoped ComplexConjugate
open Skew
variable {W : Padded I → ℝ} {h ξ : Padded I} {a₁ a₂ : Pt d → ℂ}
  {R : Matrix (Fin d) (Fin I.n) ℤ}

structure Strong (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (b : ℝ) : Prop where
  large : 100 ≤ b
  dims : (I.n:ℝ) ≤ b
  rank : (d:ℝ) ≤ b^125
  pos : ∀ i, 0 < M i
  proper : Set.InjOn (direction I V) (box M 16)
  dense : exp (-(b^168)) * Fintype.card (Padded I) ≤ (box M 1).card

lemma Strong.good (hs : Strong I V M b) : Good I V (twice M) b := by
  refine ⟨hs.large,hs.dims,hs.rank,fun i => Nat.mul_pos (by decide) (hs.pos i),?_,?_⟩
  · rw [Proper,twice_eight]
    exact hs.proper
  rw [twice_one]
  have hp : 1 ≤ b := by linarith only [hs.large]
  exact (mul_le_mul_of_nonneg_right (exp_monotone (neg_le_neg
    (pow_le_pow_right₀ hp (by decide : 168 ≤ 170)))) (Nat.cast_nonneg _)).trans
    (hs.dense.trans (Nat.cast_le.mpr (card_le_card (box_mono (by norm_num)))))

theorem Strong.mixed_found (hs : Strong I V M b) (hw : ∀ x, |W x| ≤ 1)
    (m : Bilin (Pt d)) (ha : UnitOn (box M 1) a₁) (hb : UnitOn (box M 1) a₂)
    (hh : exp (-(b^44))*((box M 1).card:ℝ)^2 ≤
      ‖mixed m (box M 1) a₁ a₂ (restricted I V M h W)‖) :
    Found I b W := by
  obtain ⟨ξ,hξ⟩ := Progression.extract (pairing I) m
    (hs.proper.mono (box_mono (by norm_num))) ha hb (restricted_cap hw)
    (fun _ hx => restricted_mem hx) (exp_pos _).le hh
  obtain ⟨c,Q,he⟩ := readout V M h ξ W m
  rw [he] at hξ
  exact ⟨d,V,twice M,c,Q,hs.good,mixed_out hs.large hs.rank (Nat.cast_nonneg _) hs.dense hξ⟩

end DG.Progression
end FourTerm
