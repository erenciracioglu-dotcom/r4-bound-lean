module

public import FourTermBound.DVXOverlapMain
public import FourTermBound.DVXAnchor
public import FourTermBound.DVXCellPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC
variable {J : Box} {b : ℝ}

lemma cavg_shift {G : Type} [AddCommGroup G] [Fintype G] (F : G → ℂ) (h : G) :
    cavg univ (fun y => F (y - h)) = cavg univ F := by
  unfold cavg
  congr 1
  exact Equiv.sum_comp (Equiv.subRight h) F

/-- The function attached to a pair (translation, character) for a cell:
the conjugate of the translated phase of the cell times the translated
character. -/
def Cell.vec (A : Cell J b) (p : Residue J × Residue J) (y : Residue J) : ℂ :=
  conj (A.value (y - p.1)) * (dual J).χ p.2 (y - p.1)

lemma Cell.value_norm (A : Cell J b) (y : Residue J) : ‖A.value y‖ ≤ 1 :=
  phase_norm A.proper y

lemma Cell.vec_mass (A : Cell J b) (p : Residue J × Residue J) : mass (A.vec p) ≤ 1 := by
  unfold mass
  apply avg.bound univ_nonempty
  intro y _
  have h : ‖A.vec p y‖ ≤ 1 := by
    unfold Cell.vec
    rw [norm_mul,Complex.norm_conj,(dual J).norm,mul_one]
    exact A.value_norm _
  exact pow_le_one₀ (norm_nonneg _) h

lemma real_mass {I : Residue J → ℝ} (hI : ∀ y, |I y| ≤ 1) :
    mass (fun y => (I y:ℂ)) ≤ 1 := by
  unfold mass
  apply avg.bound univ_nonempty
  intro y _
  have h : ‖(I y:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hI y
  exact pow_le_one₀ (norm_nonneg _) h

/-- The inner product of a real function with the function of a pair is
the Fourier coefficient of the phase of the cell times the translated
function. -/
lemma Cell.vec_ip (A : Cell J b) (I : Residue J → ℝ) (h ξ : Residue J) :
    ip (fun y => (I y:ℂ)) (A.vec (h,ξ)) =
      (dual J).coeff (fun x => A.value x * (I (x+h):ℂ)) ξ := by
  unfold ip coeff
  refine Eq.trans ?_ (cavg_shift
    (fun x => A.value x * (I (x+h):ℂ) * conj ((dual J).χ ξ x)) h)
  apply cavg.congr
  intro y _
  show (I y:ℂ) * conj (conj (A.value (y - h)) * (dual J).χ ξ (y - h)) =
    A.value (y - h) * (I (y - h + h):ℂ) * conj ((dual J).χ ξ (y - h))
  rw [sub_add_cancel,map_mul,Complex.conj_conj]
  ring

/-- The inner product of the functions of two pairs for the same cell: up
to a factor of modulus one it is the mean correlation of the phase of the
cell with its translate by the difference of the translations, against the
quotient of the two characters. -/
lemma Cell.vec_pair (A : Cell J b) (h ξ h₀ ξ₀ : Residue J) :
    ip (A.vec (h,ξ)) (A.vec (h₀,ξ₀)) =
      conj ((dual J).χ ξ₀ (h - h₀)) * cavg univ (fun x =>
        conj (A.value x) * A.value (x + (h - h₀)) * (dual J).χ (ξ - ξ₀) x) := by
  unfold ip
  refine Eq.trans ?_ (cavg.mul univ (fun x =>
    conj (A.value x) * A.value (x + (h - h₀)) * (dual J).χ (ξ - ξ₀) x)
      (conj ((dual J).χ ξ₀ (h - h₀))))
  refine Eq.trans ?_ (cavg_shift (fun x => conj ((dual J).χ ξ₀ (h - h₀)) *
    (conj (A.value x) * A.value (x + (h - h₀)) * (dual J).χ (ξ - ξ₀) x)) h)
  apply cavg.congr
  intro y _
  show conj (A.value (y - h)) * (dual J).χ ξ (y - h) *
      conj (conj (A.value (y - h₀)) * (dual J).χ ξ₀ (y - h₀)) =
    conj ((dual J).χ ξ₀ (h - h₀)) * (conj (A.value (y - h)) *
      A.value (y - h + (h - h₀)) * (dual J).χ (ξ - ξ₀) (y - h))
  have e1 : y - h + (h - h₀) = y - h₀ := by abel
  have e2 : (dual J).χ ξ₀ (y - h₀) =
      (dual J).χ ξ₀ (y - h) * (dual J).χ ξ₀ (h - h₀) := by
    rw [← (dual J).add,e1]
  have e3 : (dual J).χ (ξ - ξ₀) (y - h) =
      (dual J).χ ξ (y - h) * conj ((dual J).χ ξ₀ (y - h)) := by
    rw [(dual J).symm,(dual J).sub,(dual J).symm (y - h) ξ,(dual J).symm (y - h) ξ₀]
  rw [e1,e2,e3,map_mul,map_mul,Complex.conj_conj]
  ring

/-- The overlap bound. If the functions of two pairs for the same cell have
an inner product of size at least `ε > 0`, then the difference of the two
translations is a step `l` of the cell with `l` in twice its box, and `ε`
times the order of the group is at most a product of geometric sums whose
angles are those of the quotient of the two characters along the rows,
corrected by the quadratic phase along `l`. -/
theorem anchor_overlap (A : Cell J b) (h ξ h₀ ξ₀ : Residue J) {ε : ℝ} (hε : 0 < ε)
    (hip : ε ≤ ‖ip (A.vec (h,ξ)) (A.vec (h₀,ξ₀))‖) :
    ∃ l ∈ Progression.box A.m 2, step J A.V l = h - h₀ ∧
      ε * Fintype.card (Residue J) ≤
        ∏ j, ‖∑ t ∈ Icc (max (-(A.m j:ℤ)) (-(A.m j:ℤ) - l j))
            (min (A.m j:ℤ) ((A.m j:ℤ) - l j)),
          wave ((rowAngle J A.V (ξ - ξ₀) j + bend A.Q l j) * (t:ℝ))‖ := by
  have hN : (0:ℝ) < Fintype.card (Residue J) := by exact_mod_cast Fintype.card_pos
  rw [A.vec_pair,norm_mul,Complex.norm_conj,(dual J).norm,one_mul,cavg,card_univ,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,le_div_iff₀ hN] at hip
  have hne : (∑ x, conj (A.value x) * A.value (x + (h - h₀)) *
      (dual J).χ (ξ - ξ₀) x) ≠ 0 := by
    intro h0
    rw [h0,norm_zero] at hip
    exact absurd hip (not_le.mpr (mul_pos hε hN))
  rw [A.value_spot] at hne
  obtain ⟨v,hv,v',hv',he⟩ := spot_meet _ _ _ _ _ hne
  have hk : step J A.V (v' - v) = h - h₀ := by
    have h2 := add_left_cancel (he.trans (add_assoc _ _ _))
    rw [map_sub,h2,add_sub_cancel_left]
  have hl : v' - v ∈ Progression.box A.m 2 := by
    apply Progression.mem.mpr
    intro i
    have h1 := abs_le.mp (Progression.mem.mp hv i)
    have h2 := abs_le.mp (Progression.mem.mp hv' i)
    rw [Pi.sub_apply,Int.cast_sub,abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  obtain ⟨z,hz,hX⟩ := cell_overlap A (ξ - ξ₀) (v' - v) hl
  rw [hk] at hX
  rw [hX,norm_mul,hz,one_mul,norm_prod] at hip
  exact ⟨v' - v,hl,hk,hip⟩

end DX
end FourTerm
