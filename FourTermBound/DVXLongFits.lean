module

public import FourTermBound.DVPartnerFits

@[expose] public section

/-!
# The fit of a common cluster on a box with long edges

Written by Claude (step C4 for `SampleContacts`; DH section 3 on the kept
variables). Astra's `Cluster.Common.fits` is stated for a sampling box with
`Sides J N` (32 variables, pairwise coprime sides between `N/2` and `N`), but
its proof uses the box only through the lower bound `exp (6*B) < edge J i`
for every edge. Here the proof is repeated with that bound as the hypothesis,
for a box of any dimension, and combined with Astra's `Common.correct` into
the row data of DH section 3.
-/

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
namespace Common

/-- `Common.fits` with the lower bound on the edges as its hypothesis. -/
lemma fits_long {C : Cluster n d k f} (hC : C.Valid G L) (D₀ : Division C.M C.X)
    (V : C.Common G H₀ J L P g₀) (h : L ≤ B) (hp : Cheap D₀ J B P)
    (hedge : ∀ i, exp (6*B) < edge J i) : V.Fits D₀ := by
  have he : Slow J (B+1) (V.a₁ D₀) := hp.slow.sub V.Es le_rfl h
  have hr : RationalAt (B+L) (V.c₁ D₀) := hp.rat.sub V.Rr
  exact separate_projection hC.plane hC.count he hr (V.sum_changes D₀)
    (fun i => (exp_monotone (by linarith only [h,hC.level] :
      B+L+(L+(L+(B+1))) ≤ 6*B)).trans_lt (hedge i))

/-- The row data of DH section 3 from a common cluster, a cheap division
and long edges, for any hidden space and any box. -/
lemma rows_long {C : Cluster n d k f} (hC : C.Valid F.G L) (D₀ : Division C.M C.X)
    (V : C.Common F.G H₀ J L P g₀) {H₁ : ℝ} (h : L ≤ B) (hp : Cheap D₀ J B P)
    (hedge : ∀ i, exp (6*B) < edge J i) (hB : 16*B ≤ H₁) :
    Nonempty (RowData F H₀ J H₁ (v₀ D₀) C.S (C.center D₀) C.K P g₀) :=
  V.correct hC D₀ h hp hB (fits_long hC D₀ V h hp hedge)

end Common

end Cluster

end DH
end FourTerm
