module

public import FourTermBound.DVDNDrawSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace Chart
variable (A : Chart p w U)

def choices (h : Bool) (i : Fin I.n) (j : Option (Fin A.total)) :=
  lattice (A.pitch i j) (A.location h i j) (A.half h j)

lemma step_max (call : Call p C δ w t I f U) (i : Fin I.n) (j : Option (Fin A.total)) :
    A.pitch i j ≤ exp (1000*P p)/I.H i := by
  have hh := I.pos i
  cases j with
  | none =>
    rw [pitch]
    exact div_le_div_of_nonneg_right (one_le_exp (by linarith only [call.high_P])) (by positivity)
  | some j =>
    rw [pitch]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : exp (1000*P p) = (T p:ℝ)^1000 := by
      rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num,exp_nat_mul,time_eq]
    rw [he]
    exact A.upper_side j

lemma scale_min (call : Call p C δ w t I f U) (h : Bool) (i : Fin I.n)
    (j : Option (Fin A.total)) :
    (I.H i:ℝ)*exp (-(2000*P p)) ≤ A.half h j / A.pitch i j := by
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  rw [le_div_iff₀ (A.pitch_pos i j)]
  apply (mul_le_mul_of_nonneg_left (A.step_max call i j) (by positivity)).trans
  apply le_trans _ (half_min A call h j)
  rw [mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ hh.ne',← exp_add,exp_le_exp]
  linarith only [call.high_P]

lemma count_min (call : Call p C δ w t I f U) (h : Bool) (i : Fin I.n)
    (j : Option (Fin A.total)) :
    (I.H i:ℝ)*exp (-(2000*P p)) ≤ ((A.choices h i j).card:ℝ) :=
  lattice_lower ((one_le_exp (by positivity)).trans (raw_size call i)) (A.scale_min call h i j)

lemma count_big (call : Call p C δ w t I f U) (h : Bool) (i : Fin I.n)
    (j : Option (Fin A.total)) :
    exp (P p^12) ≤ ((A.choices h i j).card:ℝ) :=
  (raw_size call i).trans (A.count_min call h i j)

def seeds (h : Bool) : Finset (Seed A) :=
  Fintype.piFinset fun i => Fintype.piFinset (A.choices h i)

lemma mem_seeds (h : Bool) (X : Seed A) : X ∈ A.seeds h ↔ A.supports h X := by
  simp only [seeds,Fintype.mem_piFinset,choices,mem_lattice (A.pitch_pos _ _),supports]

lemma seeds_pos (call : Call p C δ w t I f U) (h : Bool) : (A.seeds h).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  apply Fintype.piFinset_nonempty.mpr
  intro j
  exact card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le (A.count_big call h i j)))

end Chart
end DN
end FourTerm
