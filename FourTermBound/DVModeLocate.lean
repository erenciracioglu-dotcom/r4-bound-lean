module

public import FourTermBound.DVModeRead
public import FourTermBound.DVModePiece
public import FourTermBound.DVDHCount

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

variable {P : DI.Sample.Path n J.n} {g : Orbit n A.d A.k} {Q : Exterior V H A.d A.k}
  {v : Vec A.k}

include hh hv in
lemma mode_locate (hn : (J.n:ℝ) ≤ b) (hf : Data A.F b)
    (a : Pt J.n → ℝ) (ha : ∀ x, |a x| ≤ 1) (hc : Bounded v 1)
    (ht : DI.threshold b < avg V.support (fun y => a y *
      Q.atPoint A.F v y (pointAt g (site P y)))) :
    ∃ o ∈ options hh A V, DI.threshold b/4 ≤ avg o.2.support (fun y =>
      a y * (placed A.F H o.1 g).test A.F (site P y)) := by
  have hp := (period hh.large Q.bound).le
  have hl : 0 < Q.q^2 := pow_pos Q.pos _
  let W := plan V hl hh.many hp
  have hb (y : Pt J.n) (_ : y ∈ V.support) :
      a y * Q.atPoint A.F v y (pointAt g (site P y)) ≤ 2 := by
    rw [Exterior.shifted]
    apply le_trans _ (by norm_num : (1:ℝ) ≤ 2)
    exact (mul_le_of_le_one_left (A.F.cap _ _).1 ((le_abs_self _).trans (ha _))).trans
      (A.F.cap _ _).2
  obtain ⟨x,hx,hs⟩ := mode_piece hh W hn _
    (fun i y => a y * (placed A.F H (Q.code W v i) g).test A.F (site P y)) hb
    (fun i hi y hy => Q.weighted hh hv hc W hf hi hy g _ (ha _)) ht
  exact ⟨(Q.code W v x,_),mem_product.mpr
    ⟨Q.code_mem hh hc W hx,listed hh.many hl hp V hx⟩,hs⟩

end DH
end FourTerm
