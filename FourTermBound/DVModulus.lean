module

public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Local
variable {d k : ℕ} {s r w L : ℝ} {V : Window d k}

theorem reduced_bound (a b z : Vec d)
    (h : ∀ i, |residual (b i)-residual (z i)| ≤ w) :
    |reduced a b - reduced a z| ≤ d * w := by
  rw [reduced,reduced,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, w := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (h i)
    _ = _ := by simp

lemma twisting_lip (h : Regular V L) (b b' : Vec d) (z z' : Vec k) (hw : 0 ≤ w)
    (hb : ∀ i, |residual (b i)-residual (b' i)| ≤ w) (hz : bounds z z' w) :
    |V.ψ (twisting V b z) - V.ψ (twisting V b' z')| ≤ L * ((1+d)*w) := by
  choose m hm using hz
  let y : Vec k := fun j => twisting V b' z' j + m j
  have he : V.ψ y = V.ψ (twisting V b' z') :=
    h.periodic _ _ fun j => ⟨m j, by simp [y]⟩
  rw [← he]
  apply h.lip _ _ _ (by positivity)
  intro j
  have eq : twisting V b z j - y j =
      (z j-z' j-m j) - (reduced (V.D j) b - reduced (V.D j) b') := by
    unfold y twisting
    ring
  rw [eq,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add (hm j) (reduced_bound _ _ _ hb))

lemma product_lip {x x' y y' u v : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y' ∧ y' ≤ 1)
    (hu : |x-x'| ≤ u) (hv : |y-y'| ≤ v) : |x*y-x'*y'| ≤ u+v := by
  rw [show x*y-x'*y' = (x-x')*y' + x*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hu)
    ((mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hv)

theorem local_estimate (h : Regular V L) (hl : 0 ≤ L) (b b' : Vec d) (z z' : Vec k)
    (hs : 0 < s) (hs' : s ≤ 1/4) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hw : 0 ≤ w)
    (hwr : w ≤ s*r) (hb : bounds b b' w) (hz : bounds z z' w) :
    |weight V s b' z' - weight V s b z| ≤ if block b s then L*(2+d)*r else 0 := by
  have ht : w ≤ s/2 := by linarith only [hwr,mul_le_mul_of_nonneg_left hr' hs.le]
  have hi : s+w < 1/2 := by linarith only [ht,hs']
  split
  next h₀ =>
    rw [abs_sub_comm, weight, weight]
    have a := h.smooth _ _ _ hr (h₀.arg_near hb hi hs hwr)
    have m := twisting_lip h b b' z z' hw (h₀.rel hb hi) hz
    have hw' : w ≤ r := hwr.trans (mul_le_of_le_one_left hr (by linarith only [hs']))
    apply (product_lip (h.cap _) (h.test _) a m).trans
    calc
      _ ≤ L*r + L*((1+d)*r) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by positivity)) hl)
      _ = _ := by ring
  next h₀ =>
    have hl₁ : weight V s b z = 0 := by
      by_contra hn
      exact h₀ fun i => (weight_block h hs hn i).trans (by linarith only [hs])
    have hl₂ : weight V s b' z' = 0 := by
      by_contra hn
      have hn' := (weight_block h hs hn).near (b:=b') (z:=b)
        (w:=w) (fun i => (hb i).symm) (by linarith only [hi,hs])
      exact h₀ fun i => (hn' i).trans (by linarith only [ht])
    simp [hl₁,hl₂]

end Local
end FourTerm
