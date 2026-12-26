module

public import FourTermBound.DVDNGap
public import FourTermBound.DVLocalScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

def mesh (p : ℕ) (I : Box) (i : Fin I.n) := (T p:ℝ) / I.H i

def tau (b : ℝ) := exp (-(b^10))

lemma E_size (hb : 100 ≤ B p) : B p ≤ E p ∧ B p^10 ≤ E p := by
  have hu : 1 ≤ B p := by linarith only [hb]
  rw [E]
  exact ⟨le_self_pow₀ hu (by decide),pow_le_pow_right₀ hu (by decide)⟩

lemma time_pos (p : ℕ) : 0 < (T p:ℝ) := by
  rw [T]
  exact (exp_pos _).trans_le (Nat.le_ceil _)

lemma mesh_pos (p : ℕ) (I : Box) (i : Fin I.n) : 0 < mesh p I i :=
  div_pos (time_pos p) (by exact_mod_cast I.pos i)

lemma mesh_small (hb : 100 ≤ B p) (hl : I.Long (K p^10)) (i : Fin I.n) :
    mesh p I i ≤ exp (-(2*E p^3)) := by
  have he := hb.trans (E_size hb).1
  have hu : 1 ≤ E p := by linarith only [he]
  have ht : log (T p:ℝ) ≤ E p^3 + 1 := by
    rw [T]
    exact (ceil_log (x:=E p^3) (one_le_pow₀ hu)).2
  have hs : 100*E p^3 ≤ K p^10 := by
    rw [K,← pow_mul]
    exact power_step he (by decide)
  have h₀ : 0 < (T p:ℝ) := time_pos p
  have h₁ : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  rw [← log_le_iff_le_exp (mesh_pos _ _ _),mesh,log_div h₀.ne' h₁.ne']
  linarith only [ht,hs,hl i,one_le_pow₀ hu (n:=3)]

lemma length_cost (hb : 100 ≤ B p) (hn : (n:ℝ) ≤ B p) :
    (n:ℝ)*(1000*(n+32:ℝ)) ≤ exp (E p^3) := by
  have he := hb.trans (E_size hb).1
  have h₁ : (n:ℝ) ≤ exp (E p) := by
    linarith only [add_one_le_exp (E p),hn,(E_size hb).1]
  have h₂ : 1000 ≤ exp 1000 := by linarith only [add_one_le_exp 1000]
  have h₃ : (n:ℝ)+32 ≤ exp (E p+32) := by
    linarith only [add_one_le_exp (E p+32),hn,(E_size hb).1]
  apply (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step he (by decide : 1 < 3),he]

lemma mesh_fits (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (hl : I.Long (K p^10)) (i : Fin I.n) :
    (I.n:ℝ)*mesh p I i ≤ jitter (tau (B p)) I.n := by
  rw [jitter,le_div_iff₀ (by positivity),mul_right_comm]
  apply (mul_le_mul (length_cost hb hn) (mesh_small hb hl i) (mesh_pos _ _ _).le
    (exp_pos _).le).trans
  rw [← exp_add,tau,exp_le_exp]
  have he := hb.trans (E_size hb).1
  linarith only [power_step he (by decide : 1 < 3),he,(E_size hb).2]

end DN
end FourTerm
