module

public import FourTermBound.DVTilt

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

def roots := Fintype.piFinset fun i => A.choices true i none

lemma roots_mem (x : Pt I.n) :
    x ∈ A.roots ↔ ∀ i, 4*tau (B p) ≤ (x i:ℝ)/I.H i ∧
      (x i:ℝ)/I.H i ≤ 1-4*tau (B p) := by
  rw [roots,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [choices,mem_lattice (A.pitch_pos _ _),pitch,location,half,one_div,inv_mul_eq_div]
  simp only [ite_true,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

lemma roots_small : A.roots ⊆ I.sites := by
  intro x hx
  replace hx := (A.roots_mem _).mp hx
  rw [I.mem]
  intro i
  obtain ⟨hl,hu⟩ := hx i
  have ht : 0 < tau (B p) := exp_pos _
  have hp : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hs : 0 ≤ (x i:ℝ)/I.H i ∧ (x i:ℝ)/I.H i < 1 :=
    ⟨by linarith only [ht,hl],by linarith only [ht,hu]⟩
  rw [le_div_iff₀ hp,zero_mul,div_lt_one hp] at hs
  exact_mod_cast hs

lemma roots_pos (call : Call p C δ w t I f U) : A.roots.Nonempty :=
  Fintype.piFinset_nonempty.mpr fun i =>
    card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans_le (A.count_big call true i none)))

include A in
lemma root_scale (call : Call p C δ w t I f U) (i : Fin I.n) :
    1 ≤ tau (B p)*I.H i := by
  have hh := (one_le_exp (show 0 ≤ P p^12 by positivity)).trans
    ((raw_size call i).trans (A.scale_min call false i none))
  simpa only [pitch,half,one_div,div_inv_eq_mul,Bool.false_eq_true,ite_false] using hh

lemma root_size (call : Call p C δ w t I f U) (i : Fin I.n) :
    (1-9*tau (B p))*I.H i ≤ ((A.choices true i none).card:ℝ) := by
  rw [choices]
  apply le_trans _ (lattice_count _ _ _)
  simp only [pitch,half,one_div,div_inv_eq_mul,ite_true]
  linarith only [A.root_scale call i]

lemma roots_lower (call : Call p C δ w t I f U) :
    (1-9*tau (B p))^I.n * I.sites.card ≤ (A.roots.card:ℝ) := by
  rw [roots,Fintype.card_piFinset,I.card,Nat.cast_prod,Nat.cast_prod]
  have hh : 0 ≤ 1-9*tau (B p) := by linarith only [tau_small A.big]
  apply le_trans _ (Smoothing.prod_mono univ (fun i => (1-9*tau (B p))*I.H i)
    (fun i => ((A.choices true i none).card:ℝ)) (fun _ => by positivity) (A.root_size call))
  rw [Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

end Chart
end DN
end FourTerm
