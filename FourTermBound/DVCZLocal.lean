module

public import FourTermBound.DVCZBalance
public import FourTermBound.DVCZTensor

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


def localWeight (A C : Finset G) (b : ℝ) (x : G) := b * conv (mass A) (mass C) x
def Outside (A C : Finset G) (b c t : ℝ) (x : G) :=
  flag (4*t ≤ |localWeight A C b x - c|)

def Usual (A C U : Finset G) (b c t : ℝ) (n : ℕ) :=
  pairSum U U (fun x y => Outside A C b c t (x-y)) ≤ size U * size U * (1/2)^n

lemma power_large (he : Even n) (ht : 0 < t) (hc : C.Nonempty)
    (hC : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ C, x-y-z ∈ B)
    (h : ¬ Usual A C U b (b/size B) t n) :
    size U * size U * (2*t)^n ≤ power U b (conv (balance A B) (mass C)) n := by
  have hw := mul_le_mul_of_nonneg_right (le_of_not_ge h)
    (show 0 ≤ (4*t)^n by positivity)
  rw [mul_assoc (size U * size U),← mul_pow,show 1/2*(4*t) = 2*t by ring] at hw
  apply hw.trans
  unfold power raw
  rw [← mul_comm,← pair_mul]
  apply pair_mono
  intro x hx y hy
  simp only [off A hc b _ (hC x hx y hy)]
  unfold Outside localWeight flag
  split_ifs with h'
  · rw [mul_one]
    exact (pow_le_pow_left₀ (by positivity) h' n).trans_eq (he.pow_abs _)
  rw [mul_zero]
  exact he.pow_nonneg _

structure Setup (Γ : Finset (CharG G)) (a L r : ℝ) (m : ℕ) (δ : ℝ) : Prop where
  scale : Scale L a
  big : 10^450 ≤ a
  rank : m*size Γ ≤ 10^90 * (a^12)^9
  reg : Reg (together Γ m) r
  copies_pos : 0 < m
  pos : 0 ≤ δ
  small : δ ≤ 1
  enough : 1 ≤ (m:ℝ)*δ

lemma Setup.trigger (h : Setup Γ a L r m δ)
    (ha : A.Nonempty) (hb : 0 < b) (hd : exp (-(L/m)) ≤ size A/b)
    (hn : 10000 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2000*L)
    (hx : (1+δ)^n ≤ moment A (ball Γ r) b n) :
    Gain A b L m Γ r (20000*log a+log m) :=
  tensor h.scale h.big h.rank h.reg ha hb hd h.copies_pos h.pos h.enough hn hn' hx

lemma Setup.present (h : Setup Γ a L r m δ) : (ball Γ r).Nonempty :=
  ball_ne Γ h.reg.pos.le

end CZ
end FourTerm
