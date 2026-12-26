module

public import FourTermBound.DVDMRead
public import FourTermBound.DVDMMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

def chartProb (S : Setup p w U m k) := avg I.sites fun i => indicator (S.active i)

def pulse (O : Outputs S) (D : Vec O.a → ℝ) :=
  avg I.sites (fun i => signal O D (S.localArg i))

theorem Motion.integrated (h : Motion O) (call : Call p C δ w t I f U)
    (hd : ∀ y, 0 ≤ D y) (hc : ∀ y, D y ≤ contrastCap (B p)) (hl : Lip D (exp (E p)))
    (hi : Integrable D volume) :
    reach (B p)^O.a * (pulse O D - siteLoss p * contrastCap (B p) -
      chartProb S * exp (-(2*E p))) ≤ chartProb S * ∫ y, D y := by
  refine integrate_moves I.sites O.real (g:=fun i => indicator (S.active i))
    (fun _ => indicator_nonneg _) hd hi (exp_pos _).le ?_
  intro y hy
  obtain ⟨z,u,hz,hu,hs,hm⟩ := h y hy
  have he := signal_change call hd hc hl hz
  have h' := avg.mono (s:=I.sites) (fun i _ => signal_moved (O:=O) call hd hl hu hs hm i)
  rw [avg.add,avg.mul_right] at h'
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mpr he).trans h')

end DT
end FourTerm
