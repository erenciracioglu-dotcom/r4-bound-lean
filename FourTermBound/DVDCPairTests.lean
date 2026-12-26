module

public import FourTermBound.DVDCTorus

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {H L : ℝ} {X Y W : G → ℝ}

open Grid
variable {m : ℕ} {K : ℝ} {T' : G → ℝ}

variable {U : G → ℝ}

/-- Upper mean against any of the permitted horizontal tests. -/
def Compared (p R η : ℝ) (f : G → ℝ) :=
  ∀ T : G → ℝ, Torus p T → av (fun x => f x*T x) ≤ R*av T + η

/-- The simultaneous inequality in DB (2), specialized to the
same masked density in both slots and constant reference 1+ε. -/
def Coupled (p ε : ℝ) (f : G → ℝ) (h : G) : Prop :=
  ∀ T : G → ℝ, Torus p T →
    av (fun x => (f x-(1+ε)^2)*f (x+h)*T x) ≤ exp (-p)

lemma Compared.shift (hc : Compared p R η f) (h : G) (ht : Torus p U) :
    av (fun x => f (x+h)*U x) ≤ R*av U + η := by
  have hh := hc _ (ht.translate (-h))
  have he : av (fun x => U (x + -h)) = av U := av_map (Equiv.addRight (-h)).bijective _
  rw [he] at hh
  have hi : av (fun x => f (x+h)*U (x+h + -h)) = av (fun x => f x*U (x + -h)) :=
    av_map (Equiv.addRight h).bijective (fun x => f x*U (x + -h))
  simpa only [add_neg_cancel_right] using hi.trans_le hh

lemma Coupled.product (hh : Coupled p ε f h) (ht : Torus p U) :
    av (fun x => togetherAt f h x * U x) ≤
      (1+ε)^2 * av (fun x => f (x+h)*U x) + exp (-p) := by
  rw [← sub_le_iff_le_add',← av_mul,← av_sub]
  apply le_trans _ (hh _ ht)
  exact (av_congr fun x => by rw [togetherAt]; ring).le

lemma Coupled.compare (hh : Coupled p ε f h) (hc : Compared p (1+ε) (exp (-p)) f)
    (he : 0 ≤ ε) (he' : ε ≤ 1/4) :
    Compared p ((1+ε)^3) (4*exp (-p)) (togetherAt f h) := by
  intro U ht
  apply (hh.product ht).trans
  have hb : (1+ε)^2 ≤ 3 := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add_right he' (1:ℝ)) 2).trans
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hb (exp_pos (-p)).le,
    mul_le_mul_of_nonneg_left (hc.shift h ht) (sq_nonneg (1+ε))]

end DC
end FourTerm
