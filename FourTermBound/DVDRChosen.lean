module

public import FourTermBound.DVDRGain
public import FourTermBound.DVDRGood

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

/-- The slopes after affinely reindexing each pair. The first index
maximizes the absolute slope and the second maximizes over its complement. -/
structure Chosen (V : Vec m → View a m) (l : ℕ) (κ : ℝ) where
  coord : Fin a → Fin l → Fin m
  sep : ∀ i, Function.Injective (coord i)
  coeff : Fin a → Vec l
  shift : Fin a → Vec l
  large : ∀ i j, κ ≤ |coeff i j|
  meas : ∀ i, Measurable (fun x => (V x).A.second i)
  top : ∀ x i, |(V x).A.second i| ≤ |(V x).A.slope i|
  ordering : ∀ x i, ∃ j, ∀ k, k ≠ j →
    |shift i k + coeff i k * x (coord i k)| ≤ |(V x).A.second i|

def Chosen.selection (W : Chosen V l κ) (hk : 0 < κ) : Selection V l κ where
  coord := W.coord
  sep := W.sep
  center i j := -(W.shift i j)/W.coeff i j
  meas := W.meas
  top := W.top
  next x i := by
    obtain ⟨j,hj⟩ := W.ordering x i
    refine ⟨j,fun k he => ?_⟩
    have hn := abs_pos.mp (hk.trans_le (W.large i k))
    apply (mul_le_mul_of_nonneg_right (W.large i k) (abs_nonneg _)).trans
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hn,sub_neg_eq_add,add_comm]
    exact hj k he

/-- Equality of the specified fiber against the explicit DR §2
integral at every target, including targets on the boundary. -/
structure Display (K : Vec a → Measure (Vec m)) (l : ℕ) (κ : ℝ) where
  V : Vec m → View a m
  chosen : Chosen V l κ
  solve : ∀ g : Vec m → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → ∀ p,
    Expected (cubeLaw m) (fun x => (V x).read g p) (∫ z, g z ∂K p)

def Display.version {K : Vec a → Measure (Vec m)} {D : ℝ}
    (W : Display K l κ) (hk : 0 < κ) (hu : κ ≤ 1) (hl : a+3 ≤ l)
    (hd : (2/κ)^(a+1)+(2/κ*2)^(a+1)*(a*l)*2 ≤ D) : Version K D where
  V := W.V
  gain := Selection.factor W.V
  good := (W.chosen.selection hk).good hk (by omega)
  finite := ((W.chosen.selection hk).estimate hk hu hl).1
  bound := ((W.chosen.selection hk).estimate hk hu hl).2.trans hd
  solve := W.solve

end DR
end FourTerm
