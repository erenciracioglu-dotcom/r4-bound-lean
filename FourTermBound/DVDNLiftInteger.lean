module

public import FourTermBound.DVDNCoeffShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)
variable {q : ℕ}

abbrev Index := Option (Fin A.total)

/-- Ordinary coefficients of C at a spatial panel, with the center
subtracted only from the constant. Upper triangle and diagonal. -/
def entry (X : A.Coeff) (s t : A.Index) (j : Fin d) :=
  (if s = t then X.val s t j/2 else X.val s t j) -
    (if s = none ∧ t = none then A.b j else 0)

def beta (X : A.Coeff) (s t : A.Index) (j : Fin d) : ℤ := nearest (A.entry X s t j)

def residuals (X : A.Coeff) (s t : A.Index) (j : Fin d) := residual (A.entry X s t j)

def charted (X : A.Coeff) := ∀ s t j, |A.residuals X s t j| ≤ 1/8

lemma entry_symm (X : A.Coeff) (s t : A.Index) (j : Fin d) :
    A.entry X s t j = A.entry X t s j := by
  simp only [entry,DM.symmetric X s t,eq_comm (a:=s) (b:=t),and_comm]

lemma beta_symm (X : A.Coeff) (s t : A.Index) :
    A.beta X s t = A.beta X t s := by
  funext j
  rw [beta,beta,A.entry_symm]

lemma entry_near {X Y : A.Coeff} {r : ℝ} (_hr : 0 ≤ r) (h : DM.congruent (2*q) X Y r)
    (s t : A.Index) (j : Fin d) :
    ∃ a : ℤ, |A.entry X s t j - A.entry Y s t j - q*a| ≤ r := by
  obtain ⟨a,ha⟩ := h s t j
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  rw [entry,entry,sub_sub_sub_cancel_right]
  split
  · refine ⟨a,?_⟩
    rw [show X.val s t j/2-Y.val s t j/2-q*a =
        (X.val s t j-Y.val s t j-2*q*a)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ha
  refine ⟨2*a,?_⟩
  rw [Int.cast_mul,Int.cast_ofNat,← mul_assoc,mul_comm (q:ℝ) 2]
  exact ha

lemma beta_mod {X Y : A.Coeff} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (h : DM.congruent (2*q) X Y r) (hy : A.charted Y) (s t : A.Index) (j : Fin d) :
    (A.beta X s t j : ZMod q) = (A.beta Y s t j : ZMod q) := by
  obtain ⟨a,ha⟩ := A.entry_near hr h s t j
  have e : A.beta X s t j = A.beta Y s t j + q*a := by
    apply nearest_eq
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    have he : A.entry X s t j - ((A.beta Y s t j:ℝ)+q*a) =
        (A.entry X s t j - A.entry Y s t j - q*a) + A.residuals Y s t j := by
      unfold residuals residual beta
      ring
    rw [he]
    apply (abs_add_le _ _).trans_lt
    linarith only [hy s t j,ha,hr']
  simp [e]

end Chart
end DN
end FourTerm
