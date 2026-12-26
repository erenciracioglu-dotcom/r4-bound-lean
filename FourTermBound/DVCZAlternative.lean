module

public import FourTermBound.DVCZLocal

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


structure Margin (L δ t : ℝ) (k n : ℕ) : Prop where
  pos : 0 < t
  big : 10000 ≤ (n:ℝ)
  even : Even n
  large : 0 < k
  cost : (k:ℝ)*n+1 ≤ 2000*L
  error : (k:ℝ)*δ ≤ 1/2
  balance : 16 ≤ (k:ℝ)*t^2

/-- CZ §2 for indicator weights. Uniform samples in the inner Bohr
set control the exceptional count, with no density dependence in it. -/
theorem alternative (h : Setup Γ a L r m δ) (p : Margin L δ t k n)
    (ha : A.Nonempty) (hc : C.Nonempty) (hb : 0 < b) (hB : B.Nonempty)
    (hd : exp (-(L/m)) ≤ size A/b) (he : exp (-(L/m)) ≤ size C/b)
    (hf : ∀ x ∈ ball Γ r, ∀ y ∈ ball Γ r, ∀ z ∈ A, x-y+z ∈ B)
    (hg : ∀ x ∈ ball Γ r, ∀ y ∈ ball Γ r, ∀ z ∈ C, x-y-z ∈ B)
    (hl : 1/2 ≤ b/size B) (hu : b/size B ≤ 1)
    (hh : (k:ℝ)*(1-b/size B) ≤ 1/2) :
    Usual A C (ball Γ r) b (b/size B) t n ∨
      Gain A b L m Γ r (20000*log a+log m) ∨ Gain C b L m Γ r (20000*log a+log m) := by
  by_cases hs : Usual A C (ball Γ r) b (b/size B) t n
  · exact Or.inl hs
  right
  have hw := power_large p.even p.pos hc hg hs
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast p.large
  have hn : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by norm_num) p.big)
  have hv := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n) hk
  rcases dichotomy hb.le p.pos.le hw with hv'|hv'
  · left
    apply h.trigger ha hb hd (n:=k*n+1)
    · push_cast; linarith only [hv,p.big]
    · push_cast; exact p.cost
    exact centered hn p.even h.present ha hB hb.le hf h.pos h.small p.error hl hu hh p.balance hv'
  right
  apply h.trigger hc hb he p.big (by linarith only [p.cost,hv])
  exact (pow_le_pow_left₀ (by linarith only [h.pos])
    (show 1+δ ≤ 2^2 by linarith only [h.small]) n).trans (unscale C h.present b n hv')

end CZ
end FourTerm
