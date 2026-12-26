module

public import FourTermBound.DVPairedSystems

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

lemma LowLaw.raise (h : LowLaw G L) (hl : L ≤ B) : LowLaw G B :=
  fun x y s t hs ht hx hy i => (h x y s t hs ht hx hy i).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_monotone hl) hs) ht)

lemma Geometry.raise (h : Geometry L G W S₀ M₀ T K₀) (hl : L ≤ B) :
    Geometry B G W S₀ M₀ T K₀ :=
  ⟨h.level.trans hl,h.dim.trans hl,h.count.trans hl,
    fun i j => (h.good i j).trans (exp_monotone hl),
    fun i j => (h.plane i j).trans (exp_monotone hl),h.target.raise hl,h.partner.raise hl,
    h.sectionMap.raise hl,h.param.raise hl,h.null⟩

namespace Pairs
variable (Q : Pairs n d k f) (A₀ : Resolution Q.allRows B)

def cluster : Cluster n d k f :=
  ⟨Q.S,A₀.M,A₀.T,A₀.K,Q.W,Q.X,Q.Z,Q.pure⟩

variable {Q}

lemma Valid.geometry (h : Q.Valid G L) (hl : 1 ≤ L) (hk : (k:ℝ) ≤ L)
    (hf : (f:ℝ) ≤ L) (hs : L ≤ B) : (Q.cluster A₀).Valid G B :=
  A₀.geometry (hl.trans hs) (hk.trans hs) (hf.trans hs)
    (fun i j => (h.good i j).trans (exp_monotone hs)) (h.target.raise hs) (h.partner.raise hs)
    h.isotropic_all

variable {Z : DivisionPair J d f B}

lemma Matched.transfer (h : Q.Matched G H₀ J L P g₀) (hv : Q.Valid G L)
    (hg : (Q.cluster A₀).Valid G B) (hs : L ≤ B) (hd : ((d+f:ℕ):ℝ) ≤ B)
    (hn : ∀ i, exp (8*B) < edge J i) (hz : Z.Fits Q.allRows (direction g₀) (Q.onSlope P)) :
    ∀ i, i ∉ Q.S.free → Z.Equation Q.S G Q.W i (direction g₀) (Q.onSlope P)
      (fun y => (principal g₀ y).2) (Q.Z ∘ motion P.1) (9*B) := by
  intro i hi
  obtain ⟨V,hf,he⟩ := h.2 i hi
  exact V.transfer Z hg hs hd (hv.rows i hi) hn (hv.isotropic i hi) hf
    (fun y => Q.restrict (hz y) hi) he

end Pairs

end DH
end FourTerm
