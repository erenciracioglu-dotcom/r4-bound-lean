module

public import FourTermBound.DVBasisReduced
public import FourTermBound.DVClassifiedAtlas

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


open _root_.FourTerm.DL.Lattice

/-- All choices are made with only the equations, time index and
width as arguments. In particular none depends on a center, a test
function or its winning orbit. -/
structure Selection (p : ℕ) (w : ℝ) {d : ℕ} (W : Kernel d) where
  n : ℕ
  r : ℕ
  k : ℕ
  o : ℕ
  a : ℕ
  l : ℕ
  dim : r+n = d
  F : Lattice.System (perp W) n
  G : Lattice.System F.core r
  e : Classes k o a l ≃ Fin n
  long : ∀ i, (T p:ℝ)^1000 < F.scale (chartWidth (B p) w) (e (.inl i))
  missing : ∀ i, F.scale (chartWidth (B p) w) (e (.inr (.inl i))) < exp (10*B p)
  actual : ∀ i, exp (10*B p) ≤ F.scale (chartWidth (B p) w) (e (.inr (.inr i))) ∧
    F.scale (chartWidth (B p) w) (e (.inr (.inr i))) ≤ (T p:ℝ)^1000
  up : ∀ i, exp (B p^100000) < F.scale (chartWidth (B p) w) (e (.inr (.inr (.inl i))))
  down : ∀ i, F.scale (chartWidth (B p) w) (e (.inr (.inr (.inr i)))) ≤ exp (B p^100000)

theorem selection_exists (p : ℕ) (w : ℝ) (W : Kernel d) : Nonempty (Selection p w W) := by
  obtain ⟨n,r,hd,F,⟨G⟩⟩ := systems W
  obtain ⟨k,o,a,l,e,hk,ho,hu,ha,hl⟩ := sort (F.scale (chartWidth (B p) w)) p
  exact ⟨⟨n,r,k,o,a,l,hd,F,G,e,hk,ho,hu,ha,hl⟩⟩

def selected (p : ℕ) (w : ℝ) (W : Kernel d) : Selection p w W :=
  Classical.choice (selection_exists p w W)

namespace Selection
variable (S : Selection p w U.W) (call : Call p C δ w t I f U)

def basis (call : Call p C δ w t I f U) : Classified p w U.W S.r S.k S.o S.a S.l where
  base := (S.F.normalized S.G S.dim call.forecast.large call.capacity call.dm_prices.hv).order S.e
  long := S.long
  omitAxis := S.missing
  usable := S.actual
  up := S.up
  down := S.down

def atlas := (S.basis call).atlas call

theorem rank_bound (y : DN.Center U) :
    ((S.atlas call).tilt call y).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  (S.atlas call).rank_failure call y

theorem comparison (y : DN.Center U) {b : ℝ} (hb : budget p w ≤ b) (hE : b^100 ≤ E p) :
    (((S.atlas call).densities call).lift y).Comparison call b :=
  (S.atlas call).comparison call y hb hE

end Selection

theorem atlas_exists (call : Call p C δ w t I f U) : Nonempty (DN.Atlas p w U) :=
  ⟨(selected p w U.W).atlas call⟩

end DL
end FourTerm
