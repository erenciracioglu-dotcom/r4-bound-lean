module

public import FourTermBound.DVChartCode
public import FourTermBound.DVCongruence

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


variable {χ : Type} [Fintype γ] {S : RealAxes W γ} {M : Matrix γ γ ℝ}

namespace Code
variable (K : Code S M χ)
open Smoothing
variable {q : ℕ}

def unroll (b : γ → ℤ) (z : χ → ℤ) : Pt d := (K.onto z (-b)).choose

lemma unroll_digit (b : γ → ℤ) (z : χ → ℤ) (i) :
    readRow (K.sheet i) (K.unroll b z) = z i := (K.onto z (-b)).choose_spec.1 i

lemma unroll_deck (b : γ → ℤ) (z : χ → ℤ) (i) :
    readRow (K.deck i) (K.unroll b z) = b i :=
  neg_injective ((K.onto z (-b)).choose_spec.2 i)

lemma determined {x y : Pt d}
    (hb : ∀ i, readRow (K.deck i) x = readRow (K.deck i) y)
    (hz : ∀ i, readRow (K.sheet i) x = readRow (K.sheet i) y) : x = y := by
  have he : S.coords (lift x) = S.coords (lift y) := by
    rw [K.along,K.along,funext hb,funext hz]
  have h := K.across x
  rw [he,funext hz,← K.across y] at h
  have e : lift x = lift y := sub_right_inj.mp h
  funext i
  exact_mod_cast (show (x i:ℝ) = y i from congrFun e i)

lemma unroll_of {x : Pt d} {b : γ → ℤ} {z : χ → ℤ}
    (hb : ∀ i, readRow (K.deck i) x = b i)
    (hz : ∀ i, readRow (K.sheet i) x = z i) :
    K.unroll b z = x :=
  K.determined (fun i => (K.unroll_deck b z i).trans (hb i).symm)
    (fun i => (K.unroll_digit b z i).trans (hz i).symm)

lemma unroll_mod {b b' : γ → ℤ} {z z' : χ → ℤ}
    (hb : ∀ i, (q:ℤ) ∣ b i - b' i)
    (hz : ∀ i, (q:ℤ) ∣ z i - z' i) :
    Matches q (K.unroll b z) (K.unroll b' z') := by
  choose c hc using hb
  choose w hw using hz
  let x := K.unroll b z
  let y := K.unroll b' z'
  let u := K.unroll c w
  have he (r : Pt d) :
      readRow r (y + DQ.times q u) = readRow r y + q * readRow r u := by
    simp only [readRow,Pi.add_apply,DQ.times,mul_add,sum_add_distrib,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have h : x = y + DQ.times q u := by
    apply K.determined
    · intro i
      rw [he]
      simp only [x,y,u,K.unroll_deck]
      linarith only [hc i]
    · intro i
      rw [he]
      simp only [x,y,u,K.unroll_digit]
      linarith only [hw i]
  intro i
  change (q:ℤ) ∣ x i - y i
  rw [h,Pi.add_apply,add_sub_cancel_left]
  exact dvd_mul_right _ _

end Code
end DL
end FourTerm
