module

public import FourTermBound.DVGridWeight

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid

def nearest (x : ℝ) : ℤ := ⌊x+1/2⌋
def residual (x : ℝ) := x-(nearest x:ℝ)

lemma nearest_eq {x : ℝ} {j : ℤ} (h : |x-j| < (1:ℝ)/2) : nearest x = j := by
  rw [nearest,Int.floor_eq_iff]
  rcases abs_lt.mp h with ⟨h₁,h₂⟩
  constructor <;> linarith

lemma close_residual {x z w : ℝ} (h : close x z w) (hw : |residual x|+w < 1/2) :
    |residual x - residual z| ≤ w := by
  obtain ⟨j,hj⟩ := h
  have he : nearest z = nearest x - j := by
    apply nearest_eq
    rw [Int.cast_sub,show z-((nearest x:ℝ)-j) = residual x-(x-z-j) by unfold residual;ring]
    exact (abs_sub _ _).trans_lt ((add_le_add le_rfl hj).trans_lt hw)
  rw [residual,residual,he,Int.cast_sub]
  convert hj using 2
  ring

lemma Grid.close.symm {x z w : ℝ} (h : close x z w) : close z x w := by
  obtain ⟨j,hj⟩ := h
  refine ⟨-j,?_⟩
  rw [Int.cast_neg, show z-x- -(j:ℝ) = -(x-z-j) by ring,abs_neg]
  exact hj

namespace Local
variable {d k : ℕ}

def block (b : Vec d) (s : ℝ) : Prop := ∀ i, |residual (b i)| ≤ s
def arg (b : Vec d) (s : ℝ) : Vec d := fun i => residual (b i)/s

lemma block.rel {b z : Vec d} {s w : ℝ} (h : block b s) (hb : bounds b z w)
    (hw : s+w < 1/2) : ∀ i, |residual (b i)-residual (z i)| ≤ w :=
  fun i => close_residual (hb i) ((add_le_add (h i) le_rfl).trans_lt hw)

lemma block.near {b z : Vec d} {s w : ℝ} (h : block b s) (hb : bounds b z w)
    (hw : s+w < 1/2) : block z (s+w) := by
  intro i
  apply le_trans _ (add_le_add (h i) (h.rel hb hw i))
  rw [abs_sub_comm]
  exact (show |residual (z i)| ≤ |residual (b i)| + |residual (z i) - residual (b i)| by
    simpa only [add_sub_cancel] using abs_add_le (residual (b i)) (residual (z i)-residual (b i)))

lemma block.arg_near {b z : Vec d} {s w r : ℝ} (h : block b s) (hb : bounds b z w)
    (hw : s+w < 1/2) (hs : 0 < s) (hr : w ≤ s*r) :
    ∀ i, |arg b s i - arg z s i| ≤ r := by
  intro i
  rw [arg,arg,← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_comm r]
  exact (h.rel hb hw i).trans hr

def Periodic (ψ : Vec k → ℝ) : Prop :=
  ∀ x y : Vec k, (∀ i, ∃ j : ℤ, x i - y i = j) → ψ x = ψ y

def Lip (F : Vec d → ℝ) (L : ℝ) : Prop :=
  ∀ (x y : Vec d) (r : ℝ), 0 ≤ r → (∀ i, |x i-y i| ≤ r) → |F x-F y| ≤ L*r

structure Window (d k : ℕ) where
  W : Vec d → ℝ
  ψ : Vec k → ℝ
  D : Fin k → Vec d

structure Regular (V : Window d k) (L : ℝ) : Prop where
  cap : ∀ x, 0 ≤ V.W x ∧ V.W x ≤ 1
  stop : ∀ x, V.W x ≠ 0 → ∀ i, |x i| ≤ 1/2
  smooth : Lip V.W L
  test : ∀ x, 0 ≤ V.ψ x ∧ V.ψ x ≤ 1
  periodic : Periodic V.ψ
  lip : Lip V.ψ L

def reduced (D : Vec d) (b : Vec d) : ℝ := ∑ i, Int.fract (D i) * residual (b i)

def twisting (V : Window d k) (b : Vec d) (z : Vec k) : Vec k :=
  fun j => z j - reduced (V.D j) b

def weight (V : Window d k) (s : ℝ) (b : Vec d) (z : Vec k) : ℝ :=
  V.W (arg b s) * V.ψ (twisting V b z)

lemma weight_nonneg {V : Window d k} {L : ℝ} (h : Regular V L)
    (s : ℝ) (b : Vec d) (z : Vec k) : 0 ≤ weight V s b z :=
  mul_nonneg (h.cap _).1 (h.test _).1

lemma weight_block {V : Window d k} {L s : ℝ} {b : Vec d} {z : Vec k} (h : Regular V L)
    (hs : 0 < s) (hw : weight V s b z ≠ 0) : block b (s/2) := by
  have hn : V.W (arg b s) ≠ 0 := left_ne_zero_of_mul hw
  intro i
  have ht := h.stop _ hn i
  rw [arg,abs_div,abs_of_pos hs,div_le_iff₀ hs] at ht
  linarith only [ht]

end Local
end FourTerm
