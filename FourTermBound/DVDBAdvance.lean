module

public import FourTermBound.DVDBOptions
public import FourTermBound.DVDBMean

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
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}

variable {J : Level G}

theorem advance (hS : Span a L H ρ m) (hF : Permits J Γ R a L H ρ m)
    (hg : Fine Γ R H ρ) (hd : size Γ ≤ L^3) (hr : Reach a L R)
    (ht : Tune L u ρ t m k n) (hh : 1+50*t ≤ J.old) (hh' : J.old ≤ 2)
    (hf : DC.Capped J.f (exp u)) (hb : exp (-9*u) ≤ J.target)
    (hp : 4*toll L a ≤ p) (hu : u ≤ L) (hs : 2/t ≤ u)
    (hc : Compared p t J.f J.g) (h₀ : DC.Capped J.g (exp u))
    (h₁ : ∀ x, exp (-10*u) ≤ J.g x) :
    Child J.parent (signed J.f J.g J.old) 0 J.target := by
  obtain ⟨w,r,Wn⟩ := hS.window hd hg
  have hn := Wn.near hr hu
  have hx := hn.control (ball_ne _ Wn.reg.pos.le)
  have hm := hx.outside.trans (missed_small ht.high Wn.span.pos ht.miss)
  apply (Bay.build Wn hF hm).contract ht.high _ hf.2 hb
  intro A hA C hC hD hE z
  rcases Wn.local_alt ht.copies ht.margin ht.density hA hC hD hE with h'|h'|h'
  · left
    have hl := Wn.inner.live
    have ha := live_of_density ((exp_pos _).trans_le hD) hl.le
    have ha' := live_of_density ((exp_pos _).trans_le hE) hl.le
    rw [show test (signed J.f J.g J.old) 0 z = signed (moved J.f z) (moved J.g z) J.old by
      ext x; simp only [test,signed,moved,sub_zero]]
    exact usual h' (ball_ne _ Wn.reg.pos.le) hn ha ha' hl (inverse_density hD hl)
      ⟨fun x => hf.1 (z+x),fun x => hf.2 _⟩ ⟨fun x => h₀.1 (z+x),fun x => h₀.2 _⟩
      Wn.close Wn.under ht hh hh' (compare_at Wn hr ht hp hs hc h₁ z)
      (floor_mean _ (fun i => h₁ (z+i)))
  · exact Or.inr (Or.inl (Bay.gain Wn hF hm h'))
  exact Or.inr (Or.inr (Bay.gain Wn hF hm h'))

omit [Fintype G] in
lemma start (hB : B.Nonempty) (hf : ∀ x, f x ≤ E)
    (he : 0 ≤ E) (hβ : 0 ≤ β) (hg : ∀ x, 0 ≤ g x) :
    Child B (signed f g β) 0 E :=
  child_trivial hB (fun x =>
    (sub_le_self (f x) (mul_nonneg hβ (hg x))).trans (hf x)) he le_rfl
end DB
end FourTerm
