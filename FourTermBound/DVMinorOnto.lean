module

public import FourTermBound.DVPrimeLift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Matrix
namespace DQ
variable {j s n a d k p r : ℕ} {D : System j s n a d k}

lemma unit_inv {b : ℤ} (hp : p.Prime) (h : ¬(p:ℤ) ∣ b) :
    ∃ z : ℤ, (p:ℤ) ∣ b*z - 1 := by
  have hg : (p:ℤ).gcd b = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)).gcd_eq_one
  have he := Int.gcd_eq_gcd_ab p b
  rw [hg,Nat.cast_one] at he
  exact ⟨(p:ℤ).gcdB b,-(p:ℤ).gcdA b,by linarith only [he]⟩

lemma minor_onto (A : Matrix (Fin j) (Fin j) ℤ)
    (hp : p.Prime) (h : ¬ (p:ℤ) ∣ A.det) (y : Pt j) :
    ∃ x, Matches p (A.mulVec x) y := by
  obtain ⟨z,hz⟩ := unit_inv hp h
  refine ⟨A.adjugate.mulVec (z • y),?_⟩
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,← mul_smul]
  intro i
  rw [Pi.smul_apply,smul_eq_mul,show A.det*z*y i-y i = (A.det*z-1)*y i by ring]
  exact dvd_mul_of_dvd_left hz _

def place {l : ℕ} (c : Fin j → Fin l) (x : Pt j) : Pt l :=
  fun i => ∑ b, if c b = i then x b else 0

lemma place_linear (c : Fin j → Fin D.m) (x : Pt j) :
    linear D.V (place c x) = (D.linearMinor c).mulVec x := by
  ext i
  simp only [linear,place,System.V,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp [System.linearMinor,Matrix.mulVec,dotProduct]

lemma System.Good.onto (h : D.Good r) : Onto D.V D.M := by
  apply lift_onto D.positive
  intro p hp hd y
  obtain ⟨c,hc⟩ := (h p hp hd).1
  obtain ⟨x,hx⟩ := minor_onto _ hp hc y
  exact ⟨place c x,by rwa [place_linear]⟩

def System.Good.inverse (h : D.Good r) : Inverse D :=
  ⟨(right_inverse h.onto).choose,(right_inverse h.onto).choose_spec⟩

end DQ
end FourTerm
