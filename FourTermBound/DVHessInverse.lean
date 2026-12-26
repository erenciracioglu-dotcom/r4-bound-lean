module

public import FourTermBound.DVCommonDiff

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {R η : ℝ} {I : Box} {Q : Quad I.n} {i j : Fin I.n}

lemma many_shifts {H : ℕ} (hR : 2 ≤ R) (hH : R^3 ≤ H) :
    ∃ M : ℕ, 0 < M ∧ R ≤ M ∧ (M:ℝ)*R ≤ H ∧ (H:ℝ) ≤ 2*M*R := by
  have hr : 1 ≤ R := by linarith only [hR]
  have hp : 0 < R := by linarith only [hR]
  let M := ⌊(H:ℝ)/R⌋₊
  have hh : 2*R ≤ H/R := by
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ hH
    linarith only [mul_le_mul_of_nonneg_right hR (sq_nonneg R)]
  have ht : (H:ℝ)/R < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : R ≤ M := by linarith only [hh,ht,hR]
  have hM := (Nat.cast_pos (α:=ℝ)).mp (hp.trans_le hm)
  refine ⟨M,hM,hm,(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),?_⟩
  exact (div_le_iff₀ hp).mp (by linarith only [ht,hm,hr])

theorem hess_inverse (hR : 2 ≤ R) (hη : 0 < η)
    (hh : 4/R ≤ η) (h : 200/R ≤ (η/2)^2) (hb : η ≤ bias I Q)
    (hside : ∀ i, R^3 ≤ I.H i) (i j : Fin I.n) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 2*R ∧
      |hessian Q i j - (b:ℝ)/q| ≤ 2*R^4 / (I.H i*(I.H j:ℝ)) := by
  have hr : 1 ≤ R := by linarith only [hR]
  have hp : 0 < R := by linarith only [hR]
  have hi : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hj : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  obtain ⟨M,hM,hm,hm',hu⟩ := many_shifts hR (hside i)
  have ha := large_corr hM hp hη hh h hb (i:=i) hm'
  obtain ⟨S,τ,hs,hs',hh⟩ := hess_many hM hp ha j
  have hδ : R^2*(R/I.H j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hj,one_mul,← pow_succ]
    exact hside j
  obtain ⟨q,b,hq,hq',he⟩ := Rotation.many hs hr hm hs' (by positivity) hδ hh
  have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨q,b,hq,hq',?_⟩
  rw [show hessian Q i j - (b:ℝ)/q = (q*hessian Q i j-b)/q by field_simp,
    abs_div,abs_of_pos hq₀]
  apply le_trans (div_le_self (abs_nonneg _) hq₁)
  rw [le_div_iff₀ (mul_pos hi hj)]
  rw [← mul_div_assoc,le_div_iff₀ hj] at he
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hj.le) (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right he hp.le]

theorem upper_inverse (hR : 2 ≤ R) (hη : 0 < η)
    (hh : 4/R ≤ η) (h : 200/R ≤ (η/2)^2) (hb : η ≤ bias I Q)
    (hside : ∀ i, R^3 ≤ I.H i) (i j : Fin I.n) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 4*R ∧
      |upper Q i j - (b:ℝ)/q| ≤ 2*R^4 / (I.H i*(I.H j:ℝ)) := by
  obtain ⟨q,b,hq,hq',he⟩ := hess_inverse hR hη hh h hb hside i j
  have hr : 0 ≤ R := by linarith only [hR]
  rcases lt_trichotomy i j with hij|hij|hij
  · refine ⟨q,b,hq,by linarith only [hq',hr],?_⟩
    simpa only [upper,Quad.coeff,ite_eq_left hij.le,ite_eq_right hij.ne,hessian] using he
  · subst j
    refine ⟨2*q,b,by omega,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hq']
    · have ht : upper Q i i - (b:ℝ)/(↑(2*q:ℕ):ℝ) = (hessian Q i i - (b:ℝ)/q)/2 := by
        simp [upper,Quad.coeff,hessian]
        ring
      rw [ht,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans he
  · refine ⟨1,0,by decide,by rw [Nat.cast_one]; linarith only [hR],?_⟩
    simp only [upper,ite_eq_right (not_le.mpr hij),Int.cast_zero,zero_div,sub_zero,abs_zero]
    positivity

end DK
end FourTerm
