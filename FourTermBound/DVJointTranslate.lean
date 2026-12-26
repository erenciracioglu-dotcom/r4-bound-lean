module

public import FourTermBound.DVJointRegular

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

open Smoothing
variable {W : Kernel d} {r : ℝ}



namespace Joint
variable {F : Pt I.n → Vec I.n → Vec d → ℝ}

lemma plus {x y : Vec d} (hx : W.mem x) (hy : W.mem y) : W.mem (x+y) := by
  intro i
  have h := hx i
  have h' := hy i
  simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib] at h h' ⊢
  rw [h,h',add_zero]

def located (h : Quality U (b^2)) {z : Vec d} (hz : U.W.mem z) (x : Pt I.n) :
    Point I U.W := ⟨x,value U.C x + z,plus (h.inside x) hz⟩

def siteAvg (U : Fiber I d) (F : Pt I.n → Vec I.n → Vec d → ℝ) (z : Vec d) :=
  avg I.sites fun i => F i (normalized I i) (value U.C i+z)

lemma express (h : Quality U (b^2)) {z : Vec d} (hz : U.W.mem z) :
    siteAvg U F z = avg I.sites fun x => read I U.W F (located h hz x) := by
  apply avg.congr
  intro x hx
  simp only [read,located,at_posn hx]

theorem translate (h : Quality U (b^2)) (hb : 100 ≤ b)
    (hn : ((d+(I.n+I.n):ℕ):ℝ) ≤ b) (hp : 0 < q) (hs : 2*(q:ℝ) ≤ exp b)
    (hf : Joint U.W q b F) {z z' : Vec d} (hz : U.W.mem z) (hz' : U.W.mem z') :
    |siteAvg U F z - siteAvg U F z'| ≤ exp (-(b^2)) := by
  rw [express h hz,express h hz']
  apply signed_on (p:=pack I U.W q) hb hn (fun x => hf.cap _ _ _ x.2.property)
    (hf.regular hb hp hs) I.present
  have hn' : (I.n:ℝ) ≤ b := (Nat.cast_le.mpr (by omega : I.n ≤ d+(I.n+I.n))).trans hn
  exact affine_match h hb hn' hp (by linarith only [hs,exp_pos b]) (pairing_affine (I:=I) (q:=q)) hz hz'

end Joint
end DM
end FourTerm
