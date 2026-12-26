module

public import FourTermBound.DVDBMasks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
open DC
variable {d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {S : Scheme} {X Y Z : G → ℝ} {ε : ℝ}

namespace Focus

/-- The only torus tests used in the iteration have rank at most L³. -/
def Checks (p L : ℝ) (f : G → ℝ) :=
  ∀ (Γ : Finset (CharG G)) (K w : ℝ), 0 ≤ K → size Γ ≤ L^3 →
    size Γ*log (2+p+size Γ+8*K) ≤ p → ∀ z : G,
      av (fun x => f x*kernel Γ K w (x+z)) ≤ 4*exp (-p)

def Compared (p L t : ℝ) (f g : G → ℝ) :=
  Checks p L (signed f g (1+t/2))

lemma single (hk : 0 ≤ K) (w : ℝ) (hd : size Γ ≤ L^3)
    (hp : size Γ*log (2+p+size Γ+8*K) ≤ p)
    (hc : Checks p L f) (z : G) :
    (sample Γ K w).mean (fun x => f (x+z)) ≤
      4*exp (-p)*size (univ : Finset G)/volume Γ K w := by
  have hx := hc Γ K w hk hd hp (-z)
  rw [← av_map (Equiv.addRight z).bijective] at hx
  simp only [Equiv.coe_addRight,add_neg_cancel_right] at hx
  have hu : 0 < size (univ : Finset G) := size_pos.mpr univ_nonempty
  rw [CZ.av_eq,ShiftRoth.avg,div_le_iff₀ hu] at hx
  rw [sample_mean,div_le_div_iff_of_pos_right (volume_pos _ _ _)]
  simpa only [mul_comm (kernel Γ K w _)] using hx

lemma pair (hk : 0 ≤ K) (w : ℝ) (hd : size Γ ≤ L^3)
    (hp : size Γ*log (2+p+size Γ+8*K) ≤ p)
    (hc : Checks p L f) (z : G) :
    (sample Γ K w).pair.mean (fun x => f (z+x)) ≤
      4*exp (-p)*size (univ : Finset G)/volume Γ K w := by
  rw [CZ.Law.pair_mean,CZ.Law.swap _ _ (fun x y => f (z+(x-y)))]
  apply CZ.Law.bound
  intro y
  simp_rw [show ∀ x, z+(x-y)=x+(z-y) from fun x => by abel]
  exact single hk w hd hp hc _

lemma compare_at (Wn : Window Γ a L H ρ R w r m)
    (hr : Reach a L R) (ht : Tune L u ρ t m k n)
    (hp : 4*toll L a ≤ p) (hs : 2/t ≤ u)
    (hc : Compared p L t f g) (hg : ∀ x, exp (-10*u) ≤ g x) (z : G) :
    (noise Γ H r).pair.mean (moved f z) ≤
      (1+t)*(noise Γ H r).pair.mean (moved g z) := by
  have hh : 12*u ≤ L := by
    have hl := div_le_self Wn.span.scale.lp.le Wn.span.mo
    linarith only [ht.high,ht.density,hl]
  have hx := pair (div_nonneg (sq_nonneg H) Wn.reg.pos.le)
    (r-r/H) Wn.rank (Wn.price hr hp) hc z
  have hy := hx.trans (Wn.exp_error hr hp hh)
  have he := exp_low (show 0 < t/2 by have := ht.margin.pos; positivity)
    (show 1/(t/2) ≤ u by rw [div_div_eq_mul_div,one_mul]; exact hs)
  have hl := floor_mean (noise Γ H r).pair (g:=moved g z) (fun _ => hg _)
  have hz := mul_le_mul he hl (exp_pos _).le (by have := ht.margin.pos; positivity)
  rw [← exp_add] at hz
  have hw := (exp_monotone (by linarith only [ht.high] : -12*u ≤ -u + -10*u)).trans hz
  rw [← neg_mul] at hy
  change (noise Γ H r).pair.mean (fun x =>
    moved f z x - (1+t/2)*moved g z x) ≤ exp (-12*u) at hy
  rw [CZ.Law.sub,CZ.Law.left] at hy
  linarith only [hy,hw]
end Focus
end DB
end FourTerm
