module

public import FourTermBound.DVDMMotion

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

namespace DL
variable {a : ℕ} {W : Kernel d} {v δ₀ : ℝ}

/-- For continuous axes the column lies in W. For a large sheet axis
the increment per sheet times v has a lift in W after translation by
an integral vector. The width of a large axis is measured by q. -/
def Lifts (W : Kernel d) (v R : ℝ) (u : Vec d) : Prop :=
  W.mem u ∨ ∃ (q : ℝ) (l : Pt d), R ≤ q ∧
    W.mem (fun i => v*(1/q)*u i + l i)

structure Axes (O : Outputs S) where
  col : Fin O.a → Vec d
  small : ∀ j, Bounded (col j) 2
  inverse : ∀ i j, mat O.E (col i) j = if i = j then 1 else 0
  lifts : ∀ i, Lifts U.W (chartWidth (B p) w) (exp (3*E p)) (col i)

lemma scale {x : Vec d} (hx : W.mem x) (c : ℝ) :
    W.mem (fun i => c*x i) := by
  intro j
  have he := congrArg (fun y => c*y) (hx j)
  simp only [rowValue,mul_sum,mul_zero] at he ⊢
  simpa only [mul_left_comm c] using he

lemma together {ι : Type} [Fintype ι] {X : ι → Vec d} (hx : ∀ j, W.mem (X j)) :
    W.mem (fun i => ∑ j, X j i) := by
  intro l
  simp only [rowValue,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => hx j l

lemma Lifts.rounded {R : ℝ} (hr : 0 < R) {u : Vec d}
    (hu : Lifts W v R u) (t : ℝ) :
    ∃ (r : ℝ) (l : Pt d), |r-t| ≤ R⁻¹ ∧
      W.mem (fun i => v*r*u i + l i) := by
  rcases hu with h|⟨q,l,hq,hm⟩
  · exact ⟨t,0,by rw [sub_self,abs_zero];positivity,by simpa using scale h (v*t)⟩
  have hp := hr.trans_le hq
  let n := ⌊q*t⌋
  refine ⟨n/q,fun i => n*l i,?_,?_⟩
  · rw [show (n:ℝ)/q-t = ((n:ℝ)-q*t)/q by field_simp,abs_div,abs_of_pos hp]
    apply (div_le_div_of_nonneg_right _ hp.le).trans
      (show 1/q ≤ R⁻¹ by rw [one_div];exact inv_anti₀ hr hq)
    rw [abs_le]
    constructor <;> linarith only [show (n:ℝ) ≤ q*t from Int.floor_le _,
      show q*t < (n:ℝ)+1 from Int.lt_floor_add_one _]
  · have he (i : Fin d) : v*(n/q)*u i + ((n*l i:ℤ):ℝ) =
        n*(v*(1/q)*u i + l i) := by push_cast;ring
    simp_rw [he]
    exact scale hm _

end DL
end DT
end FourTerm
