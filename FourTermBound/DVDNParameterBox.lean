module

public import FourTermBound.DVDNChart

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

namespace Chart
variable (A : Chart p w U)

def sides : Fin A.total → ℕ :=
  Fin.append (fun _ : Fin A.longs => T p)
    (Fin.append (side (B p) A.large.R A.large.N) (side (B p) A.small.R A.small.N))

lemma long_min (hb : 100 ≤ B p) : exp (3*B p) ≤ T p := by
  have he := (E_size hb).1
  have hh := power_step (hb.trans he) (by decide : 1 < 3)
  rw [pow_one] at hh
  rw [T]
  exact (exp_le_exp.mpr (by linarith only [hb,he,hh] : 3*B p ≤ E p^3)).trans (Nat.le_ceil _)

lemma sides_long (i : Fin A.longs) :
    A.sides (Fin.castAdd A.actual i) = T p := by
  unfold sides actual
  rw [Fin.append_left]

lemma sides_large (i : Fin A.large.n) :
    A.sides (Fin.natAdd A.longs (Fin.castAdd A.small.n i)) =
      side (B p) A.large.R A.large.N i := by
  unfold sides actual
  rw [Fin.append_right,Fin.append_left]

lemma sides_small (i : Fin A.small.n) :
    A.sides (Fin.natAdd A.longs (Fin.natAdd A.large.n i)) =
      side (B p) A.small.R A.small.N i := by
  unfold sides actual
  rw [Fin.append_right,Fin.append_right]

lemma lower (i : Fin A.total) : exp (3*B p) ≤ A.sides i := by
  unfold total at i
  cases i using Fin.addCases with
  | left j =>
    rw [A.sides_long]
    exact long_min A.big
  | right j =>
    unfold actual at j
    cases j using Fin.addCases with
    | left j =>
      rw [A.sides_large]
      exact side_long A.big A.large.size A.large.R j
    | right j =>
      rw [A.sides_small]
      exact side_long A.big A.small.size A.small.R j

lemma upper_side (i : Fin A.total) : (A.sides i:ℝ) ≤ (T p:ℝ)^1000 := by
  unfold total at i
  cases i using Fin.addCases with
  | left j =>
    rw [A.sides_long]
    have ht := (one_le_exp (show 0 ≤ 3*B p by linarith only [A.big])).trans (long_min A.big)
    exact le_self_pow₀ ht (by decide : (1000:ℕ) ≠ 0)
  | right j =>
    unfold actual at j
    cases j using Fin.addCases with
    | left j =>
      rw [A.sides_large]
      exact (side_short A.big A.large.size A.large.R j).trans (A.large.limit _)
    | right j =>
      rw [A.sides_small]
      exact (side_short A.big A.small.size A.small.R j).trans (A.small.limit _)

lemma side_pos (i : Fin A.total) : 0 < A.sides i :=
  Nat.cast_pos.mp ((exp_pos _).trans_le (A.lower i))

abbrev box : Box := ⟨A.total,A.sides,A.side_pos⟩

def parameters : Parameters p I.n d where
  box := A.box
  a := A.a
  u := A.actual
  outputs := A.outputs
  actual := A.inputs
  count := A.vars_eq
  long i := (le_log_iff_exp_le ((exp_pos _).trans_le (A.lower i))).mpr (A.lower i)

end Chart
end DN
end FourTerm
