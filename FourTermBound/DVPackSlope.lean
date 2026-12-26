module

public import FourTermBound.DVOverlap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Pack
open Grid
open scoped ComplexConjugate
variable {n : ℕ} {I : Box} {r : ℝ}

variable {α : Type} {S : Finset α} {f : Pt I.n → ℂ}
  {D : α → Pt I.n} {P : α → Pt I.n → ℝ}

def slope (P : Pt n → ℝ) (i : Fin n) := P (axis i) - P 0

lemma slope_form {P : Pt n → ℝ} (hp : Affine P) (x : Pt n) :
    P x = form (P 0) (slope P) x := by
  obtain ⟨c,v,rfl⟩ := hp
  have he : slope (form c v) = v := by
    funext i
    simp [slope,form,axis,Pi.single_apply,mul_ite]
  rw [he,show form c v 0 = c by simp [form]]

lemma slope_sub {P Q : Pt n → ℝ} (hP : Affine P) (hQ : Affine Q) (x : Pt n) :
    P x - Q x = form (P 0-Q 0) (slope P-slope Q) x := by
  rw [slope_form hP x,slope_form hQ x]
  simp only [form,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

def shiftValue (I : Box) (f : Pt I.n → ℂ) (s : Pt I.n) (x : Pt I.n) :=
  if x+s ∈ I.sites then f (x+s) else 0

lemma padded_mean {s : Pt I.n} (hs : Fits I s) (f : Pt I.n → ℂ) :
    cavg (padded I) (shiftValue I f s) = cavg I.sites f / (3:ℂ)^I.n := by
  unfold shiftValue
  rw [cavg,cavg,translate_sum hs,padding,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((3:ℂ)^I.n),div_div]

lemma pack_bias (hne : S.Nonempty) (hr : 100 ≤ r) (hn : (I.n:ℝ) ≤ r)
    (hD : ∀ i ∈ S, Fits I (D i)) (hb : exp (-r) ≤ ‖cavg I.sites f‖)
    (he : ∀ i ∈ S, ∀ x, ‖f (x+D i)-f x*wave (P i x)‖ ≤ exp (-r)/2) :
    exp (-(4*r)) ≤ ‖cavg S fun i => cavg (padded I) fun x => f x * localWave I (D i) (P i) x‖ := by
  let V := fun i => cavg (padded I) fun x => f x * localWave I (D i) (P i) x
  let z := cavg I.sites f / (3:ℂ)^I.n
  have he' : ‖z - cavg S V‖ ≤ exp (-r)/2 / (3:ℝ)^I.n := by
    rw [← cavg.const hne z]
    apply cavg.dist hne
    intro i hi
    change ‖cavg I.sites f / _ - cavg _ _‖ ≤ _
    rw [← padded_mean (hD _ hi),← cavg.sub]
    apply (cavg.norm_le_avg _ _).trans
    have h₀ (x : Pt I.n) (_hx : x ∈ padded I) :
        ‖shiftValue I f (D i) x - f x * localWave I (D i) (P i) x‖ ≤
          if x+D i ∈ I.sites then exp (-r)/2 else 0 := by
      unfold shiftValue localWave
      split
      · exact he i hi x
      · simp
    apply (avg.mono h₀).trans
    have hc : ((padded I).filter fun x => x+D i ∈ I.sites).card = I.sites.card := by
      have ht := translate_sum (hD _ hi) (fun _ => 1)
      rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at ht
      exact_mod_cast ht
    rw [avg,← sum_filter,sum_const,nsmul_eq_mul,hc,padding,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]
    have hp := I.real_card
    exact le_of_eq (by field_simp)
  have ht : exp (-(4*r)) * (3:ℝ)^I.n ≤ exp (-r)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    apply le_trans (b:=exp (-(4*r))*(exp 2)^I.n*exp 1)
    · have he₁ : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
      have he₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
      gcongr
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    linarith only [hr,hn]
  have h := norm_sub_norm_le z (cavg S V)
  rw [show ‖z‖ = ‖cavg I.sites f‖ / (3:ℝ)^I.n by
    unfold z; rw [norm_div,norm_pow]; norm_num] at h
  change _ ≤ ‖cavg S V‖
  have hp : 0 < (3:ℝ)^I.n := by positivity
  have hu := (le_div_iff₀ hp).mpr ht
  rw [div_right_comm] at he' hu
  linarith only [hu,h,he',div_le_div_of_nonneg_right hb hp.le]

theorem packed (hne : S.Nonempty) (hr : 100 ≤ r) (hn : (I.n:ℝ) ≤ r)
    (hD : ∀ i ∈ S, Fits I (D i)) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hb : exp (-r) ≤ ‖cavg I.sites f‖) (hp : ∀ i, Affine (P i))
    (he : ∀ i ∈ S, ∀ x, ‖f (x+D i)-f x*wave (P i x)‖ ≤ exp (-r)/2) :
    ∃ T ⊆ S, T.Nonempty ∧ (S.card:ℝ) ≤ exp (10*r)*T.card ∧
      ∃ v : Vec I.n, ∀ j ∈ T, load I (v-slope (P j)) ≤ exp (10*r) := by
  obtain ⟨i,hi,T,hT,hne',hsize,hc⟩ := cluster hne (present I) (fun x _ => hf x)
    (v:=fun x i => localWave I (D i) (P i) x) (fun _ _ _ _ => local_cap _ _ _ _)
    (exp_pos _) (pack_bias hne hr hn hD hb he)
  have ha : 1 ≤ exp (10*r) * (exp (-(4*r))^2 / 2) := by
    rw [sq,← exp_add,← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num)]
    linarith only [hr,add_one_le_exp (10*r+(-(4*r)+-(4*r)))]
  refine ⟨T,hT,hne',?_,slope (P i),fun j hj => ?_⟩
  · apply (le_mul_of_one_le_left (Nat.cast_nonneg _) ha).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsize (exp_pos _).le
  · have hl : 0 ≤ load I (slope (P i)-slope (P j)) := prod_nonneg fun _ _ => (pos _ _).le
    apply (le_mul_of_one_le_left hl ha).trans
    rw [mul_assoc]
    apply mul_le_of_le_one_right (exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (hc _ hj) hl).trans
      (overlap_bound (s':=D j) (hD _ hi) (slope_sub (hp i) (hp j)))

end Pack
end FourTerm
