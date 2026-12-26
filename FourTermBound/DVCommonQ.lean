module

public import FourTermBound.DVHessInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {R η T : ℝ} {I : Box} {Q : Quad I.n}

lemma common {n : ℕ} (q : Fin n → Fin n → ℕ) (a : Fin n → Pt n)
    (hq : ∀ i j, 0 < q i j) (hr : ∀ i j, (q i j:ℝ) ≤ R) :
    ∃ (p : ℕ) (A : Fin n → Pt n), 0 < p ∧ (p:ℝ) ≤ R^(n^2) ∧
    ∀ i j, (A i j:ℝ)/p = (a i j:ℝ)/q i j := by
  let p := ∏ i, ∏ j, q i j
  have hp : 0 < p := prod_pos fun i _ => prod_pos fun j _ => hq i j
  have hd (i j : Fin n) : q i j ∣ p :=
    dvd_trans (dvd_prod_of_mem (fun j => q i j) (mem_univ j))
      (dvd_prod_of_mem (fun i => ∏ j, q i j) (mem_univ i))
  choose r he using hd
  refine ⟨p,fun i j => a i j * r i j,hp,?_,?_⟩
  · have hb (i : Fin n) : ∏ j, (q i j:ℝ) ≤ R^n := by
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        Smoothing.prod_mono univ (fun j => (q i j:ℝ)) (fun _ => R) (fun j => Nat.cast_nonneg _)
          (hr i)
    simp only [p,Nat.cast_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul,sq] using
      Smoothing.prod_mono univ (fun i => ∏ j, (q i j:ℝ)) (fun _ => R^n)
        (fun _ => prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hb
  · intro i j
    rw [div_eq_div_iff (by positivity) (by exact_mod_cast (hq i j).ne'),Int.cast_mul,Int.cast_natCast,
      he i j,Nat.cast_mul]
    ring

theorem combined (hR : 2 ≤ R) (hη : 0 < η)
    (hh : 4/R ≤ η) (h : 200/R ≤ (η/2)^2) (hb : η ≤ bias I Q)
    (hside : ∀ i, R^3 ≤ I.H i)
    (hd : (4*R)^(I.n^2) ≤ T) (he : 2*R^4 ≤ T) :
    ∃ p A, Approx I Q T p A := by
  choose q b hq hq' hh' using upper_inverse hR hη hh h hb hside
  obtain ⟨p,A,hp,hp',ha⟩ := common q b hq hq'
  refine ⟨p,A,hp,hp'.trans hd,?_⟩
  intro i j
  rw [ha]
  exact (hh' i j).trans (div_le_div_of_nonneg_right he (by positivity))

lemma exp_inputs {x : ℝ} (hx : 100 ≤ x) :
    2 ≤ exp (4*x) ∧ 4/exp (4*x) ≤ exp (-x) ∧ 200/exp (4*x) ≤ (exp (-x)/2)^2 := by
  refine ⟨by linarith only [hx,add_one_le_exp (4*x)],?_,?_⟩
  · rw [div_le_iff₀ (exp_pos _),← exp_add]
    linarith only [hx,add_one_le_exp (-x+4*x)]
  · rw [div_pow,div_le_div_iff₀ (exp_pos _) (by norm_num),sq (exp (-x)),← exp_add,← exp_add]
    have he : 800 ≤ exp (-x+-x+4*x) := by
      rw [show -x+-x+4*x = x+x by ring,exp_add]
      nlinarith only [hx,add_one_le_exp x]
    linarith only [he]

theorem quadratic_bias {B : ℝ} (hB : 100 ≤ B) (hn : (I.n:ℝ) ≤ B)
    (hi : I.Long (B^10)) (hb : exp (-(B^3)) ≤ bias I Q) :
    ∃ p A, Approx I Q (exp (B^6)) p A := by
  have hu : 1 ≤ B := by linarith only [hB]
  have hx := hB.trans (le_self_pow₀ hu (by decide : (3:ℕ) ≠ 0))
  obtain ⟨hr,h₁,h₂⟩ := exp_inputs hx
  apply combined hr (exp_pos _) h₁ h₂ hb
  · intro i
    rw [← exp_nat_mul,← le_log_iff_exp_le (by exact_mod_cast I.pos i)]
    norm_num only [Nat.cast_ofNat]
    linarith only [hi i,power_step hB (by decide : 3 < 10),hx]
  · have he : 4*exp (4*B^3) ≤ exp (5*B^3) := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (show 4 ≤ exp (B^3) by linarith only [hx,add_one_le_exp (B^3)]) (exp_pos _).le)
      rw [← exp_add,exp_le_exp]
      linarith only
    apply le_trans (pow_le_pow_left₀ (by positivity) he _)
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
      (show 0 ≤ B^3 by positivity),power_step hB (by decide : 5 < 6),one_le_pow₀ hu (n:=5)]
  · apply le_trans (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (by positivity))
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [power_step hB (by decide : 3 < 6),hx]

end DK
end FourTerm
