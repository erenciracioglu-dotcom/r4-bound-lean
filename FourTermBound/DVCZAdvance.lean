module

public import FourTermBound.DVCZVolume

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

theorem advance (hS : Span a L H ρ m) (hF : Fit J Γ R a L H ρ m)
    (hg : Fine Γ R H ρ) (hd : size Γ ≤ L^3) (hr : Reach a L R)
    (ht : Tune L u ρ t m k n) (hh : 1+50*t ≤ J.old) (hh' : J.old ≤ 2)
    (hf : ∀ z, J.f z ≤ exp u) (hb : exp (-9*u) ≤ J.target)
    (hp : 4*toll L a ≤ p) (hu : u ≤ L) (hs : 2/t ≤ u)
    (hc : DC.Compared p b (4*exp (-p)) J.f) (h₀ : b ≤ 1+t/2) :
    Child J.parent J.f J.old J.target := by
  obtain ⟨w,r,hw⟩ := hS.window hd hg
  exact hw.decide hF ht hh hh' hf (hw.near hr hu)
    (hw.against hr hp hu ht.margin.pos hs hc h₀) hb

omit [Fintype G] in
lemma child_trivial (hB : B.Nonempty) (hf : ∀ x, f x ≤ E)
    (he : 0 ≤ E) (hβ : 0 ≤ β) : Child B f β E := by
  intro A ha C hc z
  have hh (x) : test f β z x ≤ E := (sub_le_self _ hβ).trans (hf _)
  have hm : density A (size B) ≤ 1^2 := by simpa only [one_pow] using density_one ha hB
  simpa only [mul_one] using node_small ha hc hB hh he zero_le_one hm

end CZ
end FourTerm
