module

public import FourTermBound.DVXPositive
public import FourTermBound.DVXProgWide
public import FourTermBound.DVXTested

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b r : ℝ} {d : ℕ}

lemma point_spread (V : Matrix (Fin d) (Fin J.n) ℤ) (m : Fin d → ℕ) (c : Pt J.n)
    (w : Pt (posCard m)) :
    Progression.point J V c (spread m w) = Progression.point J (thinRows V m) c w := by
  rw [Progression.point,Progression.point,Progression.linear,Progression.linear,spread_vecMul]

/-- Tests of a cell for wide pulses, in window form, for any centre `c`.
There is one function `w` with values in `[0,1]`, equal to one on the
points of the cell, such that for every wide pulse and every quadratic
polynomial on the cell there is a tested function equal to `w` times the
pulse of the polynomial on the slightly larger box of the cell and equal
to zero elsewhere. Sides of length zero are allowed. -/
theorem Cell.wide_test (A : Cell J b) (hD : (10:ℝ)^600 ≤ b) (hn : (J.n:ℝ) ≤ b) (c : Pt J.n) :
    ∃ w : Pt J.n → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x v, v ∈ Progression.box A.m 1 → pad J x = Progression.point J A.V c v → w x = 1) ∧
      ∀ (K κ : ℝ) (P : Tile.Wide K) (Q : _root_.FourTerm.Quad A.d), 0 ≤ K → 0 ≤ κ →
        K ≤ exp κ →
        ∃ f : Pt J.n → ℝ,
          Tested J.n f (2*(A.d+J.n)) 1 (exp (4*b^185+κ)) (exp (4*b^185+κ)) ∧
          (∀ x v, v ∈ Progression.box A.m (1+Mesh.slack b) →
            pad J x = Progression.point J A.V c v → f x = w x * P.read (Q.eval v)) ∧
          (∀ x, (∀ v ∈ Progression.box A.m (1+Mesh.slack b),
            pad J x ≠ Progression.point J A.V c v) → f x = 0) := by
  have hs : (0:ℝ) ≤ 1+Mesh.slack b := add_nonneg zero_le_one (Mesh.slack_pos b).le
  obtain ⟨w,hw,hw1,hT⟩ := (A.good hD hn).wide_test c
  refine ⟨w,hw,fun x v hv he => ?_,fun K κ P Q hK hκ hKκ => ?_⟩
  · have e := spread_squeeze A.m hv
    refine hw1 x (squeeze A.m v) (squeeze_mem A.m zero_le_one hv) ?_
    rw [← point_spread,e]
    exact he
  · obtain ⟨F,g,hData,hval,hzero⟩ := hT K κ P (thinQuad Q A.m) hK hκ hKκ
    have hdim : (posCard A.m+J.n)+(posCard A.m+J.n) ≤ 2*(A.d+J.n) := by
      have h := posCard_le A.m
      omega
    refine ⟨g.test F,(Tested.of_data g hData (fun _ => rfl)).mono hdim le_rfl le_rfl,
      fun x v hv he => ?_,fun x hx => ?_⟩
    · have e := spread_squeeze A.m hv
      have h1 := hval x (squeeze A.m v) (squeeze_mem A.m hs hv) (by
        rw [← point_spread,e]
        exact he)
      rw [h1,thinQuad_eval,e]
    · refine hzero x (fun w' hw' he => ?_)
      rw [← point_spread] at he
      exact hx (spread A.m w') ((spread_mem A.m hs w').mpr hw') he

end DX
end FourTerm
