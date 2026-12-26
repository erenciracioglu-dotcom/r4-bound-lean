module

public import FourTermBound.DVDCMasks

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

def drift (μ : G → ℝ) (x : G) : ℂ := (μ x:ℂ)-1

lemma combine {a b c d z : ℂ} (ha : ‖a-z‖ ≤ ε) (hb : ‖b-z‖ ≤ ε)
    (hc : ‖c-z‖ ≤ ε) (hd : ‖d-z‖ ≤ ε) :
    ‖2 * (a-b+Complex.I*(c-d))‖ ≤ 8*ε := by
  rw [norm_mul,Complex.norm_ofNat]
  have hu := norm_add_le (a-b) (Complex.I*(c-d))
  rw [norm_mul,Complex.norm_I,one_mul] at hu
  have h₁ := norm_sub_le (a-z) (b-z)
  have h₂ := norm_sub_le (c-z) (d-z)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  linarith only [ha,hb,hc,hd,hu,h₁,h₂]

lemma Tests.twist (h : Tests q c μ) (hχ : Char χ) (X : α → G) (W : α → ℂ)
    (hu : ∀ f, Control q c f →
      ‖cavg univ (fun x => W x*(f (X x):ℂ)) - u‖ ≤ ε) :
    ‖cavg univ (fun x => W x*(χ (X x)*drift μ (X x)))‖ ≤ 8*ε := by
  let F (i s : Bool) (x : α) := W x*(masked μ (mask χ i s) (X x):ℂ)
  have he (x : α) : W x*(χ (X x)*drift μ (X x)) =
      2*(F false true x - F false false x+Complex.I*(F true true x-F true false x)) := by
    rw [drift,extract]
    unfold F
    ring
  simp only [he,cavg.mul,cavg.add,cavg.sub]
  exact combine (hu _ (h.part χ hχ false true)) (hu _ (h.part χ hχ false false))
    (hu _ (h.part χ hχ true true)) (hu _ (h.part χ hχ true false))

lemma Control.close (h : Control q c f) (hc : 1 ≤ c) :
    ‖cavg univ (fun x => (f x:ℂ)) - 1‖ ≤ excess c := by
  rw [cavg.cast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_le,excess]
  change _ ≤ av f - 1 ∧ av f - 1 ≤ _
  constructor <;> linarith only [h.lower,h.mean,hc,le_self_pow₀ hc (by decide : (6:ℕ) ≠ 0)]

lemma Tests.simple (h : Tests q c μ) (hc : 1 ≤ c) (hx : Char χ) :
    ‖cavg univ (fun x => χ x * drift μ x)‖ ≤ 8*excess c := by
  have hu := h.twist (u:=1) (ε:=excess c) hx id (fun _ => 1) (fun f hf =>
    by simpa only [id_eq,one_mul] using hf.close hc)
  simpa only [id_eq,one_mul] using hu

end DC
end FourTerm
