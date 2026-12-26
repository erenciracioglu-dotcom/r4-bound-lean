module

public import FourTermBound.DVDFProper

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β : Type} [DecidableEq α] {m : Measure α} {a b : α}

structure Full (m : Measure α) : Prop where
  unit : ∑ x ∈ m.atoms, m.mass x = 1
  pos : ∀ x ∈ m.atoms, 0 < m.mass x

def spike (m : Measure α) (a x : α) :=
  if a ∈ m.atoms ∧ x = a then (m.mass a)⁻¹ else 0

def kernel (m : Measure α) (a x : α) :=
  if a ∈ m.atoms ∧ x ∈ m.atoms then spike m a x - 1 else 0

lemma spike_pos (m : Measure α) (a x : α) : 0 ≤ spike m a x := by
  unfold spike
  split
  · exact inv_nonneg.mpr (m.pos _ ‹_ ∧ _›.1)
  exact le_rfl

lemma kernel_cap (m : Measure α) (a x : α) : |kernel m a x| ≤ spike m a x + 1 := by
  unfold kernel
  split
  · simpa only [abs_of_nonneg (spike_pos m a x),abs_one] using abs_sub (spike m a x) 1
  rw [abs_zero]
  exact add_nonneg (spike_pos m a x) zero_le_one

lemma kernel_swap (m : Measure α) (a x : α) : kernel m a x = kernel m x a := by
  by_cases he : a = x
  · rw [he]
  simp [kernel,spike,he,Ne.symm he,and_comm]

lemma Full.spike_read (h : Full m) (ha : a ∈ m.atoms) (g : α → ℝ) :
    mass m (fun x => spike m a x * g x) = g a := by
  rw [mass,sum_eq_single_of_mem a ha]
  · simp only [spike,ha,and_self,ite_true,← mul_assoc,mul_inv_cancel₀ (h.pos a ha).ne',one_mul]
  exact fun x _ hx => by simp [spike,hx]

lemma Full.center (h : Full m) (a : α) : mass m (kernel m a) = 0 := by
  by_cases ha : a ∈ m.atoms
  · have ht := h.spike_read ha (fun _ => 1)
    simp only [mass,mul_one] at ht
    rw [mass]
    have he (x) (hx : x ∈ m.atoms) : m.mass x * kernel m a x =
        m.mass x * spike m a x - m.mass x := by
      rw [kernel,ite_eq_left (And.intro ha hx),mul_sub,mul_one]
    rw [sum_congr rfl he,sum_sub_distrib,ht,h.unit,sub_self]
  simp [mass,kernel,ha]

lemma Full.reproduce (h : Full m) (a b : α) :
    mass m (fun x => kernel m a x * kernel m b x) = kernel m a b := by
  by_cases ha : a ∈ m.atoms
  · have he x (hx : x ∈ m.atoms) :
        m.mass x*(kernel m a x*kernel m b x) =
        m.mass x*(spike m a x*kernel m b x) - m.mass x*kernel m b x := by
      rw [kernel,ite_eq_left (And.intro ha hx)]
      ring
    rw [mass,sum_congr rfl he,sum_sub_distrib]
    exact (congrArg₂ (· - ·) (h.spike_read ha (kernel m b)) (h.center b)).trans
      ((sub_zero _).trans (kernel_swap _ _ _))
  simp [mass,kernel,ha]

end DF.Tensor
end FourTerm
