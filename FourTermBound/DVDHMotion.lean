module

public import FourTermBound.DVDHSandwich
public import FourTermBound.DVDSFactor
public import FourTermBound.DVPieceDistance
public import FourTermBound.DVPieceFits
public import FourTermBound.DVBlockExtension
public import FourTermBound.DVStretchCost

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


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)
  (L : Plan V q (pieces H))

include hv
lemma same_part (hz : z ∈ (L.piece x).support) (hz' : z' ∈ (L.piece x).support) (i : Fin J.n) :
    (q:ℤ) ∣ z i-z' i ∧ |(z i:ℝ)-z' i| ≤ 2*J.H i/(pieces H:ℝ) :=
  have ht := L.distance hv (((L.piece x).mem_support z).mp hz i)
    (((L.piece x).mem_support z').mp hz' i)
  ⟨ht.1,ht.2.1⟩

include hh
lemma travel (hx : x ∈ L.starts) (hz : z ∈ (L.piece x).support) (hz' : z' ∈ (L.piece x).support) :
    Bridge (onProduct V) (steps H) (asReal z) (asReal z') := by
  refine discrete_axis (L.inside hx hz) (L.inside hx hz') hh.extends_far ?_
  intro i
  exact (hh.scaled_motion (same_part hv L hz hz' i).2 (Nat.cast_nonneg _)).trans (hv.length i)

lemma one_coordinate (hx : x ∈ L.starts) (hz : z ∈ (L.piece x).support)
    (hz' : z' ∈ (L.piece x).support) (Q : Form J.n)
    (hb : ∀ y ∈ V.support, |Q.eval (asReal y)| ≤ exp H) :
    |Q.eval (asReal z') - Q.eval (asReal z)| ≤ exp (-(20*H)) := by
  refine hh.final_motion ((travel hh hv L hx hz hz').variation Q ?_ hh.extends_far)
  rintro _ ⟨y,hy,rfl⟩
  exact hb y hy

end DH
end FourTerm
