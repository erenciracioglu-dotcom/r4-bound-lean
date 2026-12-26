module

public import FourTermBound.DVCZCompare
public import FourTermBound.DVCZPower

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {B : Finset G} {t c η : ℝ} {f g : G → ℝ} {k : ℕ}


lemma diff_le (ha : A.Nonempty) (hd : B.Nonempty) (hb : 0 ≤ b)
    (d : G) (hp : ∀ y ∈ A, d+y ∈ B) (hm : ∀ y ∈ A, -d+y ∈ B) :
    b/size B + b*diffK (balance A B) d ≤ corr A b d := by
  have he := balanced_le ha hd (fun y => d+y) (fun y => -d+y)
    hp hm (fun _ => by abel) (shift_sum (-d))
  have hg := mul_le_mul_of_nonneg_left he hb
  rw [mul_sub,mul_one_div] at hg
  unfold diffK corr
  linarith only [hg]

lemma off (A : Finset G) (hC : C.Nonempty) (b : ℝ)
    (d : G) (hp : ∀ y ∈ C, d-y ∈ B) :
    b * conv (balance A B) (mass C) d = b * conv (mass A) (mass C) d - b/size B := by
  simp only [conv,balance,sub_mul,sum_sub_distrib,mul_sub]
  rw [mixed hC _ hp,mul_one_div]

lemma unscale (A : Finset G) (hu : U.Nonempty) (b : ℝ) (n : ℕ)
    (h : size U * size U * t^n ≤ power U b (diffK (mass A)) n) :
    t^n ≤ moment A U b n := by
  apply le_of_mul_le_mul_left _ (mul_pos (size_pos.mpr hu) (size_pos.mpr hu))
  unfold moment
  rw [← pair_avg hu hu]
  exact h

lemma centered (hn : 0 < n) (heven : Even n) (hu : U.Nonempty)
    (ha : A.Nonempty) (hd : B.Nonempty) (hb : 0 ≤ b)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ A, x-y+z ∈ B)
    (hr : 0 ≤ δ) (hr' : δ ≤ 1) (hk : (k:ℝ)*δ ≤ 1/2)
    (hc : 1/2 ≤ b/size B) (hc' : b/size B ≤ 1) (hh : (k:ℝ)*(1-b/size B) ≤ 1/2)
    (hp : 16 ≤ (k:ℝ)*η)
    (hw : size U * size U * η^n ≤ power U b (diffK (balance A B)) n) :
    (1+δ)^(k*n+1) ≤ moment A U b (k*n+1) := by
  apply unscale A hu
  apply Amplify.high (W:=fun x y => corr A b (x-y)) hn heven hr hr' hk hc hc' hh hp
    (fun n => scaled_pos U (balance A B) n hb) hw
  intro x hx y hy
  apply diff_le ha hd hb _ (hf x hx y hy)
  rw [neg_sub]
  exact hf y hy x hx

lemma dichotomy (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hc : size U * size U * (2*t)^n ≤ power U b (conv f g) n) :
    size U * size U * (t^2)^n ≤ power U b (diffK f) n ∨
    size U * size U * (2^2)^n ≤ power U b (diffK g) n := by
  by_contra! h
  have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.1.le h.2
    (show 0 ≤ power U b (diffK g) n from scaled_pos U g n hb)
    (lt_of_le_of_lt (show 0 ≤ power U b (diffK f) n from scaled_pos U f n hb) h.1)
  have hs := size_nonneg U
  apply not_lt_of_ge (pow_le_pow_left₀ (by positivity) hc 2) _
  apply (compare U b f g n).trans_lt
  exact hm.trans_eq (by simp only [mul_pow,← pow_mul]; ring)

end CZ
end FourTerm
