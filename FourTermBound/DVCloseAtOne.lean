module

public import FourTermBound.DVCloseColumn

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


namespace Cluster
variable {C : Cluster n d k f} (hC : C.Valid G L)
  (D₀ : Division C.M C.X) (V : C.Common G H₀ J L P g₀)

include hC V in
lemma Common.close (hs : Sides J N) (hN : 4 ≤ N) (hL : 10 ≤ L) (j : Fin J.n) :
    ∃ p ∈ denominators L, closeColumn C.M C.X p N L j P := by
  have hx : Slow J (L+(L+L)) (matrixLine C.M V.E) := V.Es.rows hC.count hC.plane
  obtain ⟨q,hq,hd,U,hU,_⟩ := V.Rr.rows C.M
  refine ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hd⟩,fun i hi => ⟨U (axis j) i,?_⟩⟩
  have he := row_pairing (M:=C.M) (x:=C.X (motion P.1 (axis j)))
    (y:=V.E (axis j)) (z:=V.R (axis j)) (V.fast (axis j)) hi
  have hz : rowsMap C.M (V.R (axis j)) i = (U (axis j) i:ℝ) / q :=
    congrFun (hU (axis j)) i
  have hc : (q:ℝ) * matrixLine C.M C.X (motion P.1 (axis j)) i - U (axis j) i =
      q * matrixLine C.M V.E (axis j) i := by
    change (q:ℝ)*rowsMap C.M (C.X (motion P.1 (axis j))) i - _ =
      q*rowsMap C.M (V.E (axis j)) i
    rw [he,hz,mul_add,mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  rw [hc]
  exact entry_price hs hN hL hd (axis_bound hx j i)

end Cluster

end DH
end FourTerm
