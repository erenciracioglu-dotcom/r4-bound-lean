module

public import FourTermBound.DVXOrbitShift
public import FourTermBound.DVXSliceBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ
open scoped ComplexConjugate

variable {d k : ℕ} {F : Test d k} {b : ℝ} {u : Pt k} {T : Vec d → ℂ}

/-- A vertical mode against the conjugate of its translate: an integer part
of the translation comes out as a wave. -/
lemma mode_split (h : Mode F b u T) (x v' : Vec d) (q : Pt d) :
    T x * conj (T (x + (v' + asReal q))) =
      T x * conj (T (x + v')) * wave (rowValue u (F.G.cross (x + v') (asReal q))) := by
  have e : x + (v' + asReal q) = (x + v') + asReal q := by abel
  rw [e,h.law (x + v') q,map_mul,← wave.neg,neg_neg,mul_assoc]

/-- The product of a vertical mode with the conjugate of a translate changes
under an integer shift by a wave that does not depend on the point. -/
lemma mode_pair_shift (h : Mode F b u T) (x v' : Vec d) (p : Pt d) :
    T (x + asReal p) * conj (T (x + asReal p + v')) =
      T x * conj (T (x + v')) * wave (rowValue u (F.G.cross v' (asReal p))) := by
  have e : x + asReal p + v' = (x + v') + asReal p := by abel
  rw [e,h.law x p,h.law (x + v') p,map_mul,← wave.neg,neg_neg,cross_add_left,rowValue_add,
    wave.add]
  have hw : wave (-rowValue u (F.G.cross x (asReal p))) *
      wave (rowValue u (F.G.cross x (asReal p))) = 1 := by
    rw [← wave.add,neg_add_cancel,wave_zero]
  linear_combination
    (T x * conj (T (x + v')) * wave (rowValue u (F.G.cross v' (asReal p)))) * hw

/-- The real row of the multiplier of the pair function. -/
def kappa (G : Law d k) (u : Pt k) (v' : Vec d) (l : Fin d) : ℝ :=
  ∑ j, ∑ i, (u j : ℝ) * (G.Ω j i l : ℝ) * v' i

lemma kappa_row (G : Law d k) (u : Pt k) (v' y : Vec d) :
    rowValue u (G.cross v' y) = ∑ l, kappa G u v' l * y l :=
  row_cross_right G u v' y

/-- The product of a vertical mode with the conjugate of its translate by
`v'`, corrected by a wave so that it is periodic. -/
def pairH (F : Test d k) (u : Pt k) (T : Vec d → ℂ) (v' x : Vec d) : ℂ :=
  T x * conj (T (x + v')) * wave (-∑ l, kappa F.G u v' l * x l)

lemma pairH_periodic (h : Mode F b u T) (v' x : Vec d) (p : Pt d) :
    pairH F u T v' (x + asReal p) = pairH F u T v' x := by
  unfold pairH
  rw [mode_pair_shift h x v' p,kappa_row]
  have e : -∑ l, kappa F.G u v' l * (x + asReal p) l =
      -(∑ l, kappa F.G u v' l * x l) + -(∑ l, kappa F.G u v' l * asReal p l) := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  rw [e,wave.add]
  have hw : wave (∑ l, kappa F.G u v' l * asReal p l) *
      wave (-∑ l, kappa F.G u v' l * asReal p l) = 1 := by
    rw [← wave.add,add_neg_cancel,wave_zero]
  linear_combination
    (T x * conj (T (x + v')) * wave (-∑ l, kappa F.G u v' l * x l)) * hw

lemma pairH_cap (h : Mode F b u T) (v' x : Vec d) : ‖pairH F u T v' x‖ ≤ 1 := by
  unfold pairH
  rw [norm_mul,norm_mul,wave.norm,mul_one,RCLike.norm_conj]
  exact (mul_le_mul (h.cap x) (h.cap (x + v')) (norm_nonneg _) zero_le_one).trans_eq
    (mul_one 1)

/-- A vertical mode against the conjugate of its translate by `v' + q`, with
`q` an integer vector: the periodic pair function times the wave of an
affine function of the point. -/
lemma mode_shift_form (h : Mode F b u T) (v' : Vec d) (q : Pt d) :
    ∃ (c₀ : ℝ) (μ : Fin d → ℝ), ∀ x : Vec d,
      T x * conj (T (x + (v' + asReal q))) =
        pairH F u T v' x * wave (c₀ + ∑ l, μ l * x l) := by
  refine ⟨rowValue u (F.G.cross v' (asReal q)),
    fun l => kappa F.G u v' l +
      ∑ j, ∑ l', (u j : ℝ) * (F.G.Ω j l l' : ℝ) * asReal q l',fun x => ?_⟩
  rw [mode_split h x v' q,cross_add_left,rowValue_add,row_cross_left F.G u x (asReal q)]
  unfold pairH
  have e : rowValue u (F.G.cross v' (asReal q)) +
      ∑ l, (kappa F.G u v' l +
        ∑ j, ∑ l', (u j : ℝ) * (F.G.Ω j l l' : ℝ) * asReal q l') * x l =
      (∑ l, kappa F.G u v' l * x l) +
        ((∑ i, (∑ j, ∑ l, (u j : ℝ) * (F.G.Ω j i l : ℝ) * asReal q l) * x i) +
          rowValue u (F.G.cross v' (asReal q))) := by
    simp only [add_mul,sum_add_distrib]
    ring
  rw [e,wave.add (∑ l, kappa F.G u v' l * x l)]
  have hw : wave (-∑ l, kappa F.G u v' l * x l) *
      wave (∑ l, kappa F.G u v' l * x l) = 1 := by
    rw [← wave.add,neg_add_cancel,wave_zero]
  linear_combination
    (-(T x * conj (T (x + v')) *
      wave ((∑ i, (∑ j, ∑ l, (u j : ℝ) * (F.G.Ω j i l : ℝ) * asReal q l) * x i) +
        rowValue u (F.G.cross v' (asReal q))))) * hw

end DX
end FourTerm
