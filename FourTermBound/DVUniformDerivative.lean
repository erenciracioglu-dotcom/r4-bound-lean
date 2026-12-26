module

public import FourTermBound.DVSmoothDerivative

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

open Pairing
variable {γ κ : Type} {q : Finset γ} {r : Finset κ} {w : κ → γ → G}
  {f : G → ℂ} {C : Pairing G} {μ M η : ℝ}

lemma avg_translate (u : G → ℝ) (a : G) :
    avg univ (fun x => u (x+a)) = avg univ u :=
  congrArg (fun t : ℝ => t/((univ : Finset G).card:ℝ)) (Equiv.sum_comp (Equiv.addRight a) u)

lemma diff_mean (f : G → ℂ) (h : G) :
    avg univ (fun x => ‖diff f h x‖) ≤ power f := by
  have he : avg univ (fun x => ‖f (x+h)‖^2+‖f x‖^2) =
      2 * power f := by
    rw [avg.add,avg_translate (fun x => ‖f x‖^2),two_mul]
    rfl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← he,← avg.mul]
  apply avg.mono
  intro x _
  rw [diff,norm_mul,RCLike.norm_conj]
  nlinarith only [sq_nonneg (‖f (x+h)‖ - ‖f x‖)]

def strength (s : Finset α) (t : Finset β) (v : β → α → G) (f : G → ℂ) (h : G) :=
  avg t (fun z => avg univ (fun x => ‖smooth s (v z) (diff f h) x‖))

lemma strength_cap (hs : s.Nonempty) (ht : t.Nonempty) (hp : power f ≤ 1) (h : G) :
    strength s t v f h ≤ 1 := by
  apply avg.bound ht
  intro z _
  apply (avg.mono fun x _ => cavg.norm_le_avg _ (fun i => diff f h (x + v z i))).trans
  rw [avg.commute]
  apply avg.bound hs
  intro i _
  rw [avg_translate (fun x => ‖diff f h x‖)]
  exact (diff_mean _ _).trans hp

theorem uniform_strength (hv : Spread s t v δ L) (ht : t.Nonempty) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : C.Flat f ε) (hp : power f ≤ 1) (hη : 0 ≤ η) (he : δ + ε * L ≤ η^2) :
    avg univ (strength s t v f) ≤ η := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hη
  apply (second univ_nonempty _).trans
  apply le_trans _ ((flat_derivative hv hε hδ hf hp).trans he)
  apply avg.mono
  intro h _
  exact (second ht _).trans (avg.mono fun z _ => second univ_nonempty _)

end DG
end FourTerm
