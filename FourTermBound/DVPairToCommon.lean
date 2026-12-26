module

public import FourTermBound.DVPairGeometry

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

namespace Pairs
variable {Q : Pairs n d k f}

open Cluster
variable (A₀ : Resolution Q.allRows B) {Z : DivisionPair J d f B} {C : ℝ}

theorem Matched.link (h : Q.Matched G H₀ J L P g₀) (hv : Q.Valid G L)
    (hg : (Q.cluster A₀).Valid G B) (hs : L ≤ B) (hd : ((d+f:ℕ):ℝ) ≤ B)
    (hn : ∀ i, exp (8*B) < edge J i) (hz : Z.Fits Q.allRows (direction g₀) (Q.onSlope P))
    (he : 9*B ≤ C) (hc : (k:ℝ)*(9*B) ≤ C) :
    Nonempty ((Q.cluster A₀).Common G H₀ J C P g₀) := by
  have ht : 1 ≤ B := hg.level
  have hb : B ≤ C := by linarith only [ht,he]
  have hh := h.transfer A₀ hv hg hs hd hn hz
  obtain ⟨z,t,hz',ht',hp,hr,ha⟩ := Z.collect (by linarith only [ht]) he hc hh
  obtain ⟨hm,a,hx⟩ := A₀.lines (complement (direction g₀) Z.e Z.r)
    (complement (Q.onSlope P) Z.E Z.D) hz
  have hid (y) :
      middle A₀.T A₀.K (Q.onSlope P) Z.E Z.D a y =
        Z.fast (direction g₀) (Q.onSlope P) y := Prod.ext (hx y).symm rfl
  refine ⟨⟨Z.e,Z.r,a,Z.E,Z.D,Z.es.raise hb,Z.Es.raise hb,Z.rr.raise hb,Z.Dr.raise hb,
    z,t,hz',ht',hp,hr,h.1,hm,?_,?_⟩⟩
  · intro y
    change direction g₀ y = Z.e y + (middle A₀.T A₀.K (Q.onSlope P) Z.E Z.D a y).1 + Z.r y
    rw [hid]
    simp only [DivisionPair.fast]
    abel
  intro y i hi
  change (rowsMap Q.S (principal g₀ y).2 + Q.Z (motion P.1 y) -
    pairCorrection Q.S G Q.W (Z.left y)
      (middle A₀.T A₀.K (Q.onSlope P) Z.E Z.D a y) (Z.right y)) i = z y i + t y i
  rw [hid]
  exact ha i hi y

end Pairs

end DH
end FourTerm
