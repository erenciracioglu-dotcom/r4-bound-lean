module

public import FourTermBound.DVDGPadded

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {q : ℕ} [NeZero q] {a c : ZMod q}

def e (a : ZMod q) := wave ((a.val:ℝ)/q)

lemma e_int (j : ℤ) : e (j : ZMod q) = wave ((j:ℝ)/q) := by
  let a : ZMod q := j
  have ha : ((a.val:ℤ) : ZMod q) = (j : ZMod q) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp ha).dvd
  have he : (j:ℝ) - a.val = q * (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hg : (j:ℝ)/q = (a.val:ℝ)/q + k := by
    field_simp
    linarith only [he]
  rw [hg,wave.add,wave.integer,mul_one]
  rfl

lemma e_nat (j : ℕ) : e (j : ZMod q) = wave ((j:ℝ)/q) := by
  simpa only [Int.cast_natCast] using e_int (q:=q) (j:ℤ)

omit [NeZero q] in
lemma e_zero : e (0 : ZMod q) = 1 := by simp [e]

lemma e_add (a c : ZMod q) : e (a+c) = e a * e c := by
  have he : a+c = ((a.val+c.val:ℕ) : ZMod q) := by simp
  rw [he,e_nat,Nat.cast_add,add_div,wave.add]
  rfl

lemma e_one (a : ZMod q) (h : e a = 1) : a = 0 := by
  let r := (a.val:ℝ)/q
  have hu : 4*|residual r| ≤ 0 := by
    simpa only [show wave r = 1 from h,sub_self,norm_zero] using (wave.lower r)
  have he : r = (nearest r:ℝ) := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    change |residual r| = 0
    linarith only [hu,abs_nonneg (residual r)]
  have hp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hl : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hp.le
  have hh : r < 1 := (div_lt_one hp).mpr (by exact_mod_cast a.val_lt)
  rw [he] at hl hh
  have hk : nearest r = 0 := by
    have hl' : 0 ≤ nearest r := by exact_mod_cast hl
    have hh' : nearest r < 1 := by exact_mod_cast hh
    omega
  rw [hk,Int.cast_zero] at he
  exact (ZMod.val_eq_zero a).mp (Nat.cast_eq_zero.mp
    ((div_eq_zero_iff.mp he).resolve_right hp.ne'))

end DG
end FourTerm
