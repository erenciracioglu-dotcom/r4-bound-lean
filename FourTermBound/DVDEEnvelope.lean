module

public import FourTermBound.DVDETorus
public import FourTermBound.DVAngleModes

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Torus
variable {α : Type} {s : Finset α} {X : α → Vec m} {f : α → ℝ} {z w : Vec m}

def UnitValue (s : Finset α) (f : α → ℝ) := ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1

def Regular (s : Finset α) (X : α → Vec m) (f : α → ℝ) (L r : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, dist (X x) (X y) ≤ exp (-L) → f x - f y ≤ r

variable (hs : s.Nonempty)

lemma accurate (hf : UnitValue s f) (he : Regular s X f L r) (hr : 0 ≤ r)
    {i : α} (hi : i ∈ s) :
    |f i - envelope hs X f L (X i)| ≤ r := by
  have h₀ : envelope hs X f L (X i) ≤ f i := by
    simpa only [dist_self,mul_zero,add_zero] using envelope_upper hs X f L (X i) hi
  rw [abs_of_nonneg (sub_nonneg.mpr h₀),sub_le_comm]
  apply le_min ((sub_le_self _ hr).trans (hf i hi).2)
  apply Finset.le_inf'
  intro j hj
  by_cases hh : dist (X i) (X j) ≤ exp (-L)
  · exact (sub_le_comm.mp (he i hi j hj hh)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (dist_nonneg _ _)))
  have hp := mul_le_mul_of_nonneg_left (le_of_not_ge hh) (exp_pos L).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hp
  linarith only [hp,(hf i hi).2,(hf j hj).1,hr]

def plain (m : ℕ) : Law 0 m where
  Ω _ _ _ := 0
  alternating x j := by simp

def test (X : α → Vec m) (hf : UnitValue s f) (L : ℝ) : Test 0 m where
  G := plain m
  F _ z := envelope hs X f L z
  cap _ z := envelope_bounds hs (fun x hx => (hf x hx).1) X L z
  invariant x z p q := by
    have he : (plain m).cross x (asReal p) = 0 := by ext; simp [Law.cross,plain]
    rw [he,add_zero]
    exact envelope_period _ _ _ _ _ _

lemma data (hf : UnitValue s f) (hl : 100 ≤ L) (hm : (m:ℝ) ≤ L)
    (X : α → Vec m) : Data (test hs X hf L) (2*L) := by
  refine ⟨by linarith only [hl],by simp; linarith only [hl],by linarith only [hl,hm],
    fun _ i => Fin.elim0 i,?_⟩
  intro x y z w r hr _ _ _ _ _ hz
  have ht : exp L * (m*r) ≤ exp (2*L)*r := by
    rw [← mul_assoc,two_mul,exp_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hm,add_one_le_exp L]) (exp_pos _).le) hr
  have hw : Bounded (w-z) r := fun i => (abs_sub_comm (w i) (z i)).trans_le (hz i)
  exact abs_sub_le_iff.mpr ⟨(envelope_near hs hz hr X f L).trans ht,
    (envelope_near hs hw hr X f L).trans ht⟩

end Torus

end DE
end FourTerm
