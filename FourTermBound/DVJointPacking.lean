module

public import FourTermBound.DVAffineMatch
public import FourTermBound.DVSignedModulus
public import FourTermBound.DVDMFold
public import FourTermBound.DVCongruence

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

/-- Distance modulo q in the real chart representatives. -/
def closeMod (q : ℕ) (x y : Vec d) (r : ℝ) :=
  ∀ i, ∃ t : ℤ, |x i-y i-q*t| ≤ r

lemma quotient_close (hp : 0 < q) {x y : Vec d}
    (he : bounds (quotient q x) (quotient q y) r) : closeMod q x y (q*r) := by
  intro i
  obtain ⟨t,ht⟩ := he i
  have hq : (0:ℝ) < q := by exact_mod_cast hp
  refine ⟨t,?_⟩
  unfold quotient at ht
  convert mul_le_mul_of_nonneg_left ht hq.le using 1
  rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq]
  congr 1
  field_simp

def digits (q : ℕ) (x : Pt n) : Vec n := quotient q (fun i => x i)

lemma digits_match (hp : 0 < q) {x y : Pt n} (he : bounds (digits q x) (digits q y) r)
    (hs : (q:ℝ)*r < 1) : Matches q x y := by
  intro i
  obtain ⟨t,ht⟩ := quotient_close hp (x:=fun i => (x i:ℝ)) (y:=fun i => (y i:ℝ)) he i
  change |(x i:ℝ)-y i-q*t| ≤ q*r at ht
  have hc : |x i-y i-q*t| < (1:ℤ) := by exact_mod_cast ht.trans_lt hs
  rw [abs_lt] at hc
  exact ⟨t,by omega⟩

lemma fold_near {x y : Vec n} (h : bounds x y r) (i : Fin n) :
    |folded x i - folded y i| ≤ 4*r := by
  choose a ha using h
  let z := fun i => y i + (a i:ℝ)
  have he : folded z = folded y := folded_period fun j =>
    ⟨a j,by simp [z]⟩
  rw [← he]
  exact folded_near (fun i => by unfold z; rw [← sub_sub];exact ha i) i

def pairing (I : Box) (q : ℕ) (x : Pt I.n) : Vec (I.n+I.n) :=
  Fin.append (posn I x) (digits q x)

lemma pairing_affine (i : Fin (I.n+I.n)) :
    Affine fun x => pairing I q x i := by
  cases i using Fin.addCases with
  | left j => simp only [pairing,Fin.append_left];exact posn_affine _
  | right j =>
    simp only [pairing,Fin.append_right,digits,quotient,div_eq_mul_inv]
    exact (Affine.coord j).mul_right _

end DM
end FourTerm
