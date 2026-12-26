module

public import FourTermBound.DVCZTransfer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth Grid
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G} {z v : Vec m}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

lemma weight_cap (hb : 0 ≤ b) (hc : C.Nonempty) (z : G) :
    0 ≤ localWeight A C b z ∧ localWeight A C b z ≤ b/size A := by
  constructor
  · exact mul_nonneg hb (sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (mass_nn _ _))
  apply le_trans (b:=b*∑ y, 1/size A * mass C y)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mass_le _ _) (mass_nn _ _)) hb
  rw [← mul_sum,mass_one hc,mul_one,mul_one_div]

lemma charge {d q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ D)
    (hq : 0 ≤ q) (hq' : q ≤ E) (hc : 1/2 ≤ c) (hc' : c ≤ 1)
    (ht : 0 ≤ t) (hp : 0 ≤ β) :
    d*(q-β) ≤ (c+4*t)*q - (c-4*t)*β + (D*E+β)*flag (4*t ≤ |d-c|) := by
  unfold flag
  split_ifs with h
  · rw [mul_one,mul_sub]
    linarith only [mul_le_mul hd' hq' hq (hd.trans hd'),mul_nonneg hd hp,
      mul_nonneg (show 0 ≤ c+4*t by linarith) hq,
      mul_le_mul_of_nonneg_right (show c-4*t ≤ 1 by linarith) hp]
  rw [mul_zero,add_zero,mul_sub]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge h)
  exact sub_le_sub (mul_le_mul_of_nonneg_right (by linarith only [h₂]) hq)
    (mul_le_mul_of_nonneg_right (by linarith only [h₁]) hp)

lemma absorb (hc : 1/2 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1/100)
    (hp : 1+50*t ≤ β) : (c+4*t)*(1+t)-(c-4*t)*β ≤ -t := by
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ c-4*t by linarith)
  nlinarith only [h,mul_le_mul_of_nonneg_right hc ht,mul_le_mul_of_nonneg_right ht' ht,ht]

lemma stopped (hb : 0 ≤ b) (hC : C.Nonempty) (hd : b/size A ≤ D)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ E)
    (hc : 1/2 ≤ c) (hc' : c ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/100)
    (hp : 1+50*t ≤ β) (hm : μ.mean f ≤ 1+t)
    (hx : (D*E+β)*μ.mean (Outside A C b c t) ≤ t) :
    μ.mean (fun x => localWeight A C b x * (f x-β)) ≤ 0 := by
  have hw := μ.mono (f:=fun x => localWeight A C b x * (f x-β))
    (g:=fun x => (c+4*t)*f x - (c-4*t)*β + (D*E+β)*Outside A C b c t x)
    (fun x => charge (weight_cap hb hC x).1 ((weight_cap hb hC x).2.trans hd)
      (hf x) (he x) hc hc' ht (by linarith only [ht,hp]))
  rw [Law.add,Law.sub,Law.left,Law.const,Law.left] at hw
  linarith only [hw,hx,absorb hc ht ht' hp,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ c+4*t by linarith)]

end CZ
end FourTerm
