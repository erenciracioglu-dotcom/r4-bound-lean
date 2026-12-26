module

public import FourTermBound.DVDNEdgeMass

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

def edgeTest (p : ℕ) (w : ℝ) (U : Fiber I d) (j : Fin I.n) (i : Pt I.n) :=
  barrier p w U i * edge p j 0 (normalized I i) +
  barrier p w U i * edge p j 1 (normalized I i)

lemma edge_nn (call : Call p C δ w t I f U) (j : Fin I.n) (u : ℝ) (i : Pt I.n) :
    0 ≤ barrier p w U i * edge p j u (normalized I i) :=
  mul_nonneg (barrier_cap call _).1 (edge_bound _ _ _ _).1

lemma sum_edges (call : Call p C δ w t I f U) {i : Pt I.n} (hi : i ∈ I.sites)
    (h : ¬ interior p I i) :
    barrier p w U i ≤ ∑ j, edgeTest p w U j i := by
  unfold interior at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  apply le_trans _ (single_le_sum (f:=fun j => edgeTest p w U j i)
    (fun k _ => add_nonneg (edge_nn call k 0 i) (edge_nn call k 1 i)) (mem_univ j))
  obtain ⟨ha,hb⟩ := (I.mem _).mp hi j
  have h₀ : 0 ≤ normalized I i j :=
    div_nonneg (by exact_mod_cast ha) (by positivity)
  have h₁ : normalized I i j ≤ 1 :=
    (div_le_one (show 0 < (I.H j:ℝ) by exact_mod_cast I.pos j)).mpr (by exact_mod_cast hb.le)
  change ¬ (8*tau (B p) ≤ normalized I i j ∧ normalized I i j ≤ 1-8*tau (B p)) at hj
  unfold edgeTest
  by_cases hx : 8*tau (B p) ≤ normalized I i j
  · have hg : |normalized I i j-1| ≤ 8*tau (B p) := by
      rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [lt_of_not_ge fun hh => hj ⟨hx,hh⟩]
    rw [edge_major hg,mul_one]
    exact le_add_of_nonneg_left (edge_nn call _ _ _)
  have hg : |normalized I i j-0| ≤ 8*tau (B p) := by
    rw [sub_zero,abs_of_nonneg h₀]
    exact (lt_of_not_ge hx).le
  rw [edge_major hg,mul_one]
  exact le_add_of_nonneg_right (edge_nn call _ _ _)

lemma missed (call : Call p C δ w t I f U) {i : Pt I.n} (hi : i ∈ I.sites) :
    core p w U f i - central p I (core p w U f) i ≤ ∑ j, edgeTest p w U j i := by
  have hh : 0 ≤ ∑ j, edgeTest p w U j i :=
    sum_nonneg fun _ _ => add_nonneg (edge_nn call _ 0 i) (edge_nn call _ 1 i)
  by_cases he : interior p I i
  · simpa only [central,ite_eq_left he,sub_self] using hh
  rw [central,ite_eq_right he,sub_zero]
  apply le_trans _ (sum_edges call hi he)
  unfold core
  split
  next h => rw [barrier_one call h];exact (call.sparse.bounds i hi).2
  exact (barrier_cap call i).1

theorem boundary (call : Call p C δ w t I f U) :
    avg I.sites (core p w U f) - avg I.sites (central p I (core p w U f)) ≤
      (I.n:ℝ)*(2*(share p w U * (19*tau (B p)) + exp (-(E p^6)))) := by
  rw [← avg.sub]
  apply (avg.mono fun _ hi => missed call hi).trans
  rw [← avg.commute_sum _ _ (edgeTest p w U)]
  have he (j : Fin I.n) : avg I.sites (edgeTest p w U j) ≤
      2*(share p w U * (19*tau (B p)) + exp (-(E p^6))) := by
    rw [two_mul]
    unfold edgeTest
    rw [avg.add]
    exact add_le_add (edge_mass call _ _) (edge_mass call _ _)
  apply (sum_le_sum fun j _ => he j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end DN
end FourTerm
