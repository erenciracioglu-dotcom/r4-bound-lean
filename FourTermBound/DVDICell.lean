module

public import FourTermBound.DVDIMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

/-- Encode a progression by the residue and the next grid point
in step units. Truncate the length and leave a whole cell at the end. -/
def advance (g q a : ℕ) := g - (a/q)%g
def blocks (g l : ℕ) := l/g - 1
def trim (g l : ℕ) := g*blocks g l

variable {g q a l H : ℕ}

lemma advance_le (g q a : ℕ) : advance g q a ≤ g := Nat.sub_le _ _

lemma encode_base (hg : 0 < g) (q a : ℕ) :
    a+q*advance g q a = a%q + q*(g*(a/q/g+1)) := by
  have he : a/q + advance g q a = g*(a/q/g+1) := by
    rw [advance,Nat.mul_add,Nat.mul_one]
    have ht := Nat.mod_add_div (a/q) g
    have hh := Nat.mod_lt (a/q) hg
    omega
  rw [← he,Nat.mul_add,← add_assoc,Nat.mod_add_div]

lemma trim_fit (hg : 0 < g) (hl : 4*g ≤ l) :
    0 < trim g l ∧ trim g l + g ≤ l ∧ l ≤ trim g l + 2*g := by
  have hh : 1 ≤ l/g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  have he : trim g l + g = g*(l/g) := by
    rw [trim,blocks,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  have hm := Nat.mod_add_div l g
  have ht := Nat.mod_lt l hg
  omega

lemma index_le (b : ℝ) (hH : 0 < H) (ha : a ≤ H) :
    ((a/grain b H:ℕ):ℝ) ≤ exp (b/2) := by
  have hg := grain_pos b hH
  have h₀ : 0 < (grain b H:ℝ) := by exact_mod_cast hg
  have hh : (H:ℝ) ≤ exp (b/2)*grain b H := by
    have he := grain_ge b H
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (grain b H:ℝ)] at he
    exact he
  apply le_of_mul_le_mul_right _ h₀
  apply le_trans _ hh
  exact_mod_cast (Nat.div_mul_le_self a (grain b H)).trans ha

end DI
end FourTerm
