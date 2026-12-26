module

public import FourTermBound.DVDCTwice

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

variable {A B C D : Form G}

open scoped ComplexConjugate
variable {μ : G → ℝ} {χ ψ : G → ℂ}


variable {α : Type} [Fintype α] {u : ℂ} {W : α → ℂ} {X : α → G}
  {H : G × G → ℂ}

variable (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
  (hμ : Tests q c μ) (hH : Char H) (h : Quad A B C D)

variable {l r : ℝ} {u₁ u₂ : G × G → ℂ}


def small (H u : G × G → ℂ) (r : ℝ) :=
  ‖cavg univ (fun x => H x * u x)‖ ≤ r

omit [AddCommGroup G] in
lemma small.add (h₁ : small H u₁ l) (h₂ : small H u₂ r) :
    small H (u₁ + u₂) (l+r) := by
  unfold small
  simp only [Pi.add_apply,mul_add,cavg.add]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

def deviation (A B C D : Form G) (μ : G → ℝ) (x : G × G) : ℂ :=
  (μ (A x):ℂ) * μ (B x) * μ (C x) * μ (D x) - 1

omit [Fintype G] in
lemma expand (A B C D : Form G) (μ : G → ℝ) :
    deviation A B C D μ =
      (drift μ ∘ A + drift μ ∘ B) + (drift μ ∘ C + drift μ ∘ D) +
      (chunk A B C D μ μ μ + chunk A C B D μ 1 μ + chunk A D B C μ 1 1) +
      (chunk B C A D μ 1 μ + chunk B D A C μ 1 1 + chunk C D A B μ 1 1) := by
  ext x : 1
  simp only [deviation,Pi.add_apply,Function.comp_apply,chunk,drift,Pi.one_apply,Complex.ofReal_one]
  ring

include hq he hc hμ hH h in
theorem discrepancy :
    small H (deviation A B C D μ) (416*excess c) := by
  have hn : Control q c (1 : G → ℝ) := neutral q hc
  have ha {X Y : Form G} (hh : Free X Y) : small H (drift μ ∘ X) (8*excess c) :=
    one_active hc hμ hH hh
  have hh := ((ha h.ab).add (ha h.ab.swap)).add ((ha h.cd).add (ha h.cd.swap))
  have hp {J K L M : Form G} (hh' : Quad J K L M) {f g : G → ℝ}
      (hf : Control q c f) (hg : Control q c g) :
      small H (chunk J K L M μ f g) (64*excess c) :=
    two_active hq he hc hμ hH hh' hf hg
  have hbc : Quad B C A D := ⟨h.bc,h.ab.swap,h.bd,h.ac.swap,h.cd,h.ad⟩
  have hbd : Quad B D A C := ⟨h.bd,h.ab.swap,h.bc,h.ad.swap,h.cd.swap,h.ac⟩
  have hcd : Quad C D A B := ⟨h.cd,h.ac.swap,h.bc.swap,h.ad.swap,h.bd.swap,h.ab⟩
  have hl := ((hp h hμ.full hμ.full).add (hp h.fourth hn hμ.full)).add (hp h.third hn hn)
  have hr := ((hp hbc hn hμ.full).add (hp hbd hn hn)).add (hp hcd hn hn)
  rw [expand]
  exact ((hh.add hl).add hr : _ ≤ _).trans_eq (by ring)

end DC
end FourTerm
