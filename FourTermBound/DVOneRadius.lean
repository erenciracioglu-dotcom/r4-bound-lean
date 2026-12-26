module

public import FourTermBound.DVModulus
public import FourTermBound.DVCorrection
public import FourTermBound.DVResolution

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid
namespace Local
variable {d k a : ℕ} {s L r g μ : ℝ} {V : Window d k}

def Margin (I : Box) (f : Pt I.n → ℝ) (g : ℝ) (A : Fin d → Quad I.n)
    (Z : Fin k → Quad I.n) (V : Window d k) (s μ : ℝ) : Prop :=
  0 < ∑ x ∈ I.sites,
    ((f x-g) * liftedWeight V s (value A x) (value Z x) -
      if block (value A x) s then μ else 0)

/-- Finite form of the center average. There is no regularity requirement on the matrix D.
The admissible interval for the chosen inner radius has constant relative length. -/
theorem one_radius {I : Box} {f : Pt I.n → ℝ} {A : Fin d → Quad I.n} {Z : Fin k → Quad I.n}
    (ha : 0 < a)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1)
    (h : Regular V L) (hl : 0 ≤ L) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hm : 2*(L*(2+d)*r) ≤ μ)
    (hscore : Margin I f g A Z V s μ) :
    ∃ (Q : Fin (d+k) → Quad I.n) (u : ℝ), s*r/4 ≤ u ∧ u ≤ s*r ∧
      Score I f Q u ((1+(a:ℝ)⁻¹)*u) (discount g a (d+k)) := by
  obtain ⟨Z',hz⟩ := corrected_quad V A Z
  have h₁ : s*r ≤ 1/4 := (mul_le_of_le_one_right hs.le (by linarith only [hr'])).trans hs'
  obtain ⟨M,hM,hw₁,hw₂,hw₃⟩ := resolution (mul_pos hs hr) h₁ ha
  let u := (a:ℝ)/M
  let Q : Fin (d+k) → Quad I.n := Fin.append A Z'
  let F : Vec (d+k) → ℝ := fun z => weight V s (left z) (right z)
  let W : Pt I.n → ℝ := fun x => liftedWeight V s (value A x) (value Z x)
  let e : Pt I.n → ℝ := fun x => if block (value A x) s then L*(2+d)*r else 0
  have he (x : Pt I.n) (_hx : x ∈ I.sites) : 0 ≤ e x := by
    unfold e
    split <;> positivity
  have ht (x : Pt I.n) (_hx : x ∈ I.sites) (z : Vec (d+k))
      (hb : bounds (value Q x) z ((↑(a+1:ℕ):ℝ)/M)) : |F z-W x| ≤ e x := by
    have hb₁ : bounds (value A x) (left z) ((↑(a+1:ℕ):ℝ)/M) := by
      rw [← left_value A Z']
      exact fun i => hb (Fin.castAdd k i)
    have hb₂ : bounds (corrected V (value A x) (value Z x)) (right z) ((↑(a+1:ℕ):ℝ)/M) := by
      rw [← hz, ← right_value A Z']
      exact fun i => hb (Fin.natAdd d i)
    unfold F W e
    rw [weight_corrected h]
    exact local_estimate h hl _ _ _ _ hs hs' hr.le hr' (by positivity) hw₃ hb₁ hb₂
  have hh : 0 < ∑ x ∈ I.sites, ((f x-g)*W x - 2*e x) := by
    apply lt_of_lt_of_le hscore
    apply sum_le_sum
    intro x _
    apply sub_le_sub le_rfl
    unfold e
    split
    · exact hm
    · exact mul_zero _ |>.le
  obtain ⟨z,hz'⟩ := select_center I f Q F W e ha hM hf hg
    (fun _ => weight_nonneg h _ _ _) he ht hh
  exact ⟨move Q z,u,hw₁,hw₂,hz'⟩

end Local
end FourTerm
