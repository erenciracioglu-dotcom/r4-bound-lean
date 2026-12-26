module

public import FourTermBound.DVCoeffTranslate
public import FourTermBound.DVDNBaseLaw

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
variable {q : ℕ}

lemma cost_6 (call : Call p C δ w t I f U) : 2000*P p+10 ≤ P p^6 := by
  have h : 100 ≤ P p := by linarith only [call.high_P]
  have h' := power_step h (by decide : 1 < 2)
  rw [pow_one] at h'
  linarith only [call.high_P,h',power_step h (by decide : 2 < 6)]

lemma panel_count (call : Call p C δ w t I f U) :
    (DM.size (Option (Fin A.total)) d:ℝ) ≤ P p^6 := by
  rw [DM.size_eq,Fintype.card_option,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  have h : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have hx : (A.total:ℝ)+1 ≤ 2*P p := by linarith only [call.high_P,call.B_P,h]
  have hp : 0 < P p := by linarith only [call.high_P]
  apply (mul_le_mul hx (mul_le_mul hx (call.capacity.trans call.B_P) (by positivity)
    (by positivity)) (by positivity) (by positivity)).trans
  linarith only [power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 3 < 6),
    pow_pos hp 3]

theorem mixed_range (call : Call p C δ w t I f U) :
    DM.Range U (A.choices true) (P p^6) (K p) := by
  have he := cost_6 call
  have hp := call.high_P
  have ht : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have hu : 1 ≤ P p := by linarith only [hp]
  have hk := (one_le_pow₀ hu (n:=1000)).trans call.late.rank
  refine ⟨by linarith only [he,hp],by linarith only [he,hp,call.B_P,call.dimension],
    A.panel_count call,⟨?_,?_,?_⟩,?_,fun i =>
      (le_self_pow₀ hk (by decide : (10:ℕ) ≠ 0)).trans (call.long i),call.ranked⟩
  · rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [hp,ht,he,call.B_P,add_one_le_exp (P p^6)]
  · intro i j
    unfold choices lattice
    exact ⟨_,_,rfl⟩
  · intro i j
    exact (mul_le_mul_of_nonneg_left
      (exp_monotone (by linarith only [he] : -(P p^6) ≤ -(2000*P p))) (Nat.cast_nonneg _)).trans
        (A.count_min call true i j)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hu (by decide)).trans call.late.rank

lemma modulus_room (call : Call p C δ w t I f U) (hq : q ≤ T p) :
    ((2*q:ℕ):ℝ) ≤ exp (P p^6) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
    (Nat.cast_le.mpr hq) (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← time_eq,← exp_add,exp_le_exp]
  linarith only [call.high_P,cost_6 call]

def homogeneous (u : Pt A.total) : Option (Fin A.total) → ℤ
  | none => 1
  | some i => u i

lemma size_point (call : Call p C δ w t I f U) {u : Pt A.total} (hu : u ∈ A.box.sites) :
    ∀ j, |(A.homogeneous u j:ℝ)| ≤ exp (P p^6)/2 := by
  intro j
  cases j with
  | none =>
    simp only [homogeneous,Int.cast_one,abs_one]
    linarith only [add_one_le_exp (P p^6),call.high_P,cost_6 call]
  | some i =>
    obtain ⟨hl,hh⟩ := (A.box.mem u).mp hu i
    have h₁ : (0:ℝ) ≤ u i := by exact_mod_cast hl
    have h₂ : (u i:ℝ) ≤ A.sides i := by exact_mod_cast hh.le
    rw [homogeneous,abs_of_nonneg h₁,le_div_iff₀ (by norm_num)]
    apply (mul_le_mul (h₂.trans (A.upper_side i))
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (by norm_num) (by positivity)).trans
    rw [← time_eq,← exp_nat_mul,← exp_add,exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [cost_6 call,call.high_P]

lemma aligned (u : Pt A.total) (X : Inputs A) :
    DM.mulPt (X.1+X.2) (A.homogeneous u) = A.place X u := by
  funext i
  rw [DM.mulPt,Fintype.sum_option]
  simp only [homogeneous,Pi.add_apply,mul_one,place]

end Chart
end DN
end FourTerm
