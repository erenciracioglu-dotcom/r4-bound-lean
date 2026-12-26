module

public import FourTermBound.DVDHExterior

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


open Stretch CX Smoothing
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

namespace Exterior
variable (Q : Exterior V H d k) {v : Vec k} (hw : Bounded v 1)
  (W : Plan V (Q.q^2) (pieces H))

def basePoint (x : Fin J.n → ℕ) := (W.piece x).present.choose

lemma base_inside (x : Fin J.n → ℕ) : Q.basePoint W x ∈ (W.piece x).support :=
  (W.piece x).present.choose_spec

def code (v : Vec k) (x : Fin J.n → ℕ) :=
  let y := Q.basePoint W x
  encode H (Q.front v y) Q.q (Q.u y) (Q.t y)

include hh hw
lemma code_mem (hx : x ∈ W.starts) : Q.code W v x ∈ keys d k H := by
  obtain ⟨h₁,h₂⟩ := Q.bounded hh hw (W.inside hx (Q.base_inside W x))
  exact encode_mem hh.large h₁ h₂ Q.pos Q.bound _ _

include hv
lemma frozen (hf : Data F b) (hx : x ∈ W.starts) (hz : z ∈ (W.piece x).support)
    (g : Signal.Pair d k) :
    |Q.atPoint F v z g - DN.Menu.read F H (Q.code W v x) g| ≤ DI.threshold b/16 := by
  have ht := Q.base_inside W x
  obtain ⟨hu,hv'⟩ := Q.respect _ _ (fun i => (same_part hv W hz ht i).1)
  obtain ⟨he,hs⟩ := Q.varies hh hv W v hx ht hz
  exact accuracy hh hf (Q.bounded hh hw (W.inside hx hz)).1 he hs Q.pos hu hv' g

lemma weighted (hf : Data F b) (hx : x ∈ W.starts) (hz : z ∈ (W.piece x).support)
    (g : Orbit n d k) (y : Pt n) {a : ℝ} (ha : |a| ≤ 1) :
    a * Q.atPoint F v z (pointAt g y) ≤
      a * (placed F H (Q.code W v x) g).test F y + DI.threshold b/16 := by
  rw [placed_read,← sub_le_iff_le_add',← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans
    (Q.frozen hh hv hw W hf hx hz _)

end Exterior

end DH
end FourTerm
