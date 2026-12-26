module

public import FourTermBound.DVJointPacking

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


/-- A signed function tested on a chart and spatial labels.
Modular arguments only have to agree modulo q. -/
structure Joint (W : Kernel d) (q : ℕ) (b : ℝ)
    (F : Pt n → Vec n → Vec d → ℝ) : Prop where
  cap : ∀ x Y z, W.mem z → |F x Y z| ≤ exp b
  lip : ∀ x x' Y Y' z z' r, W.mem z → W.mem z' → 0 ≤ r →
    Matches q x x' → (∀ i, |Y i-Y' i| ≤ r) → closeMod q z z' r →
    |F x Y z - F x' Y' z'| ≤ exp b*r

namespace Joint
variable {F : Pt I.n → Vec I.n → Vec d → ℝ}

abbrev Point (I : Box) (W : Kernel d) := Pt I.n × {z : Vec d // W.mem z}

def pack (I : Box) (W : Kernel d) (q : ℕ) (x : Point I W) : Vec (d+(I.n+I.n)) :=
  Fin.append (quotient q x.2.val) (pairing I q x.1)

def read (I : Box) (W : Kernel d) (F : Pt I.n → Vec I.n → Vec d → ℝ) (x : Point I W) :=
  F x.1 (folded (posn I x.1)) x.2.val

lemma packed {x y : Point I W} (h : bounds (pack I W q x) (pack I W q y) r) :
    bounds (quotient q x.2.val) (quotient q y.2.val) r ∧
    bounds (posn I x.1) (posn I y.1) r ∧ bounds (digits q x.1) (digits q y.1) r := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [pack,Fin.append_left] using h (Fin.castAdd (I.n+I.n) i)
  · simpa only [pack,pairing,Fin.append_right,Fin.append_left] using
      h (Fin.natAdd d (Fin.castAdd I.n i))
  simpa only [pack,pairing,Fin.append_right] using h (Fin.natAdd d (Fin.natAdd I.n i))

lemma regular (h : Joint W q b F) (hb : 100 ≤ b) (hp : 0 < q) (hs : 2*(q:ℝ) ≤ exp b)
    (x y : Point I W) (t : ℝ) (ht : 0 ≤ t)
    (hc : bounds (pack I W q x) (pack I W q y) t) :
    |read I W F x - read I W F y| ≤ exp b * (exp b*t) := by
  obtain ⟨hz,hy,hd⟩ := packed hc
  have he : (4:ℝ) ≤ exp b := by linarith only [hb,add_one_le_exp b]
  by_cases hs' : (q:ℝ)*t < 1
  · apply h.lip _ _ _ _ _ _ _ x.2.property y.2.property (by positivity)
      (digits_match hp hd hs')
    · exact fun i => (fold_near hy i).trans (mul_le_mul_of_nonneg_right he ht)
    intro i
    obtain ⟨a,ha⟩ := quotient_close hp hz i
    exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right (by linarith only [hs,he]) ht)⟩
  apply (abs_sub _ _).trans
  apply (add_le_add (h.cap _ _ _ x.2.property) (h.cap _ _ _ y.2.property)).trans
  rw [← mul_two]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith only [hs',mul_le_mul_of_nonneg_right hs ht]

end Joint
end DM
end FourTerm
