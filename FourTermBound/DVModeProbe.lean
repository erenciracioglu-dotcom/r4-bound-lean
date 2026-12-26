module

public import FourTermBound.DVModeLocate
public import FourTermBound.DVModeLimits
public import FourTermBound.DVDJInput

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

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b (firstCost b) (exp (-b)) t}
  {u : Pt t}

def probe (V : Progressions m) (f : Pt n → ℂ) (P : DI.Sample.Path n m) (a : Pt m → ℝ) :=
  cavg V.support fun y => f (site P y) * wave (a y)

def tested (A : DI.Item) (g : Orbit n A.d A.k) (w : Pt n → ℝ) (b : ℝ)
    (o : OptionSet A m) (x : Pt n) : ℂ :=
  ((w x * (placed A.F (modeLog b) o.1 g).test A.F x : ℝ) : ℂ)

def choices (A : DI.Item) (J : Box) (hb : 100 ≤ b) := options (mode_budget hb) A (whole J)

theorem probe_row (hb : 100 ≤ b) (hn : J.n = 32) (ht : (t:ℝ) ≤ 2*b)
    (h : Shape W g P K₀) (hw : ∀ x, |w x| ≤ 1)
    (hu : u ∈ rowsAt W.test (w ∘ site P) θ) :
    ∃ o ∈ choices A J hb, DI.threshold (modeScale b)/4 ≤
      ‖probe o.2 (tested A g w b o) P (fun y => rowValue u (θ y))‖ := by
  have ha : ∀ y, |(w ∘ site P) y| ≤ 1 := fun _ => hw _
  obtain ⟨Q,v,z,hv,hz,hs⟩ := h.reading (mode_space hb) ha hu
  have hn' : (J.n:ℝ) ≤ modeScale b := by
    rw [hn,Nat.cast_ofNat]
    exact le_trans (by linarith only [hb]) (mode_room hb)
  obtain ⟨o,ho,he⟩ := mode_locate (mode_budget hb) (whole_slice (hb.trans (mode_room hb)) J)
    hn' (W.data.increase (mode_room hb)) _ (Signal.oriented_bound hz ha θ u)
    hv ((tiny_room hb ht).trans_lt hs) (A:=A) (g:=g) (P:=P) (Q:=Q)
  refine ⟨o,ho,he.trans ?_⟩
  exact Signal.unrotate hz _ _ _ _ (fun y =>
    (placed A.F (modeLog b) o.1 g).test A.F (site P y))

end DH
end FourTerm
