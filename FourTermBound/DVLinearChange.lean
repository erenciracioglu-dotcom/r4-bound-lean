module

public import FourTermBound.DVCommonQ

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Smoothing
variable {I : Box} {Q : Quad I.n} {p m : ℕ} {R ε : ℝ} {A : Fin I.n → Pt I.n}
    {x : Pt I.n} {i : Fin I.n}

abbrev doubled (I : Box) : Box where
  n := I.n
  H j := 2*I.H j
  pos j := Nat.mul_pos (by decide) (I.pos j)

lemma in_double (hx : x ∈ I.sites) (hm : m ≤ I.H i) : x+m • axis i ∈ (doubled I).sites := by
  rw [Box.mem]
  intro j
  have h := (I.mem _).mp hx j
  by_cases he : j = i
  · subst j
    simp [axis]
    omega
  · simp [axis,he]
    omega

lemma shift_size (x : Pt I.n) (he : 0 ≤ ε) (hm : (m:ℝ) ≤ ε * I.H i)
    (j : Fin I.n) :
    |((x+m • axis i) j:ℝ) - x j| ≤ ε * (doubled I).H j := by
  by_cases h : j = i
  · subst j
    simp [axis]
    linarith only [hm,Nat.cast_nonneg (α:=ℝ) m]
  · simp [axis,h]
    positivity

lemma congruent_shift (x : Pt I.n) (i : Fin I.n) (hm : p ∣ m) :
    Matches p (x+m • axis i) x := by
  intro j
  rw [Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hm) _

lemma Approx.shift_error (h : Approx I Q R p A) (hx : x ∈ I.sites)
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hm : (m:ℝ) ≤ ε * I.H i) :
    |eval₂ (remainder Q p A) (x+m • axis i) - eval₂ (remainder Q p A) x| ≤
      (I.n:ℝ)^2 * (2*ε*(4*R)) := by
  have hm' : m ≤ I.H i := Nat.cast_le.mp (hm.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) he))
  have hx' : x ∈ (doubled I).sites := by
    simpa using in_double hx (Nat.zero_le (I.H i))
  apply slow_change (I:=doubled I) _ (in_double hx hm') hx' (shift_size x hε hm)
  intro j k
  apply (h.close j k).trans
  have hj : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have hk : 0 < (I.H k:ℝ) := by exact_mod_cast I.pos k
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp; ring)

lemma phase_linear (Q : Quad I.n) (x : Pt I.n) (i : Fin I.n) (m : ℕ) :
    linearForm Q.l (x+m • axis i) = linearForm Q.l x + m*Q.l i := by
  rw [map_add,map_nsmul,nsmul_eq_mul]
  simp [linearForm,axis,Pi.single_apply, apply_ite]

lemma Approx.wave_error (h : Approx I Q R p A) (hx : x ∈ I.sites) (hd : p ∣ m)
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hm : (m:ℝ) ≤ ε * I.H i) :
    ‖wave (Q.eval (x+m • axis i)) - wave (m*Q.l i) * wave (Q.eval x)‖ ≤
      8*((I.n:ℝ)^2 * (2*ε*(4*R))) := by
  have hr : Matches (p*(1:ℤ).natAbs) (x+m • axis i) x := by
    simpa using congruent_shift x i hd
  obtain ⟨z,hz⟩ := intval_shift A h.pos (by decide : (1:ℤ) ≠ 0) hr
  rw [Int.cast_one,div_one] at hz
  rw [← wave.add]
  have h₁ (a : ℝ) : wave (a+z) = wave a := by rw [wave.add,wave.integer,mul_one]
  rw [← h₁ (m*Q.l i + Q.eval x)]
  apply (wave.variation _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 8)
  apply le_trans _ (h.shift_error hx hε he hm)
  rw [full_eval Q (x+m • axis i) p A,full_eval Q x p A,phase_linear,← hz]
  exact le_of_eq (congrArg abs (by ring))


lemma Approx.mult_error {η : ℝ} (h : Approx I Q R p A) (hb : η ≤ bias I Q)
    (hd : p ∣ m) (hε : 0 ≤ ε) (he : ε ≤ 1) (hm : (m:ℝ) ≤ ε * I.H i) :
    4*|residual (m*Q.l i)| * η ≤ 8*((I.n:ℝ)^2 * (2*ε*(4*R))) + 2*ε := by
  let f (x : Pt I.n) := wave (Q.eval x)
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (wave.lower _) (norm_nonneg _))
  rw [← norm_mul,sub_one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (cavg I.sites (fun x => f (x+m • axis i))) _).trans
  apply add_le_add
  · rw [norm_sub_rev,← cavg.mul]
    exact cavg.dist I.present fun x hx => h.wave_error hx hd hε he hm
  · apply (I.move_shift i m f (fun x => (wave.norm _).le)).trans
    rw [div_le_iff₀ (by exact_mod_cast I.pos i)]
    linarith only [hm]

end DK
end FourTerm
