module

public import FourTermBound.DVCZExceptional
public import FourTermBound.DVCZAtWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

structure Tune (L u ρ t : ℝ) (m k n : ℕ) : Prop where
  margin : Margin L (1/m) t k n
  small : t ≤ 1/100
  copies : k ≤ m
  high : 10^5 ≤ u
  density : 30*u ≤ L/m
  room : 1/t ≤ u
  miss : 3/ρ ≤ u
  power : 200*u ≤ n

omit [Fintype G] [AddCommGroup G] in
lemma inverse_density (h : exp (-30*u) ≤ density A b)
    (hb : 0 < b) : b/size A ≤ exp (30*u) := by
  rw [neg_mul,exp_neg,density,div_eq_mul_inv] at h
  rw [div_eq_mul_inv,← inv_le_inv₀ (by positivity)
    (by have := size_pos.mpr (live_of_density
      (lt_of_lt_of_le (exp_pos _) (show exp (-(30*u)) ≤ density A b by
        rw [exp_neg]; exact h)) hb.le); positivity)]
  simpa only [mul_inv_rev,inv_inv] using h

namespace Window
variable (Wn : Window Γ a L H ρ R w r m)
include Wn

theorem decide (hF : Fit J Γ R a L H ρ m) (ht : Tune L u ρ t m k n)
    (hh : 1+50*t ≤ J.old) (hh' : J.old ≤ 2)
    (hf : ∀ z, J.f z ≤ exp u) (hn : (noise Γ H r).Near (ball Γ r) (exp (-100*u)))
    (hc : ∀ z, (noise Γ H r).pair.mean (fun x => J.f (z+x)) ≤ 1+t)
    (hb : exp (-9*u) ≤ J.target) : Child J.parent J.f J.old J.target := by
  have hx := hn.control (ball_ne _ Wn.reg.pos.le)
  have hm := hx.outside.trans (missed_small ht.high Wn.span.pos ht.miss)
  apply (Wn.build hF hm).contract ht.high _ hf hb
  intro A hA C hC hd he z
  rcases Wn.local_alt ht.copies ht.margin ht.density hA hC hd he with hu|hg|hg
  · left
    have hs := Wn.inner.live
    have ha := live_of_density ((exp_pos _).trans_le hd) hs.le
    have ha' := live_of_density ((exp_pos _).trans_le he) hs.le
    exact hu.done (ball_ne _ Wn.reg.pos.le) hn ha ha' hs (inverse_density hd hs)
      (f:=fun x => J.f (z+x)) (fun _ => J.nn _) (fun _ => hf _)
      Wn.close Wn.under ht.margin.pos.le ht.small hh (hc z)
      (exceptional ht.high ht.margin.pos ht.room ht.power hh')
  · exact Or.inr (Or.inl (Wn.gain hF hm hg))
  exact Or.inr (Or.inr (Wn.gain hF hm hg))
end Window

end CZ
end FourTerm
