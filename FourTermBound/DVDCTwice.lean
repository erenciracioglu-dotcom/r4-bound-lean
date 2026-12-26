module

public import FourTermBound.DVDCContrast
public import FourTermBound.DVDCCharPair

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

include hc hμ hH in
lemma one_active (hab : Free A B) :
    ‖cavg univ (fun x => H x * drift μ (A x))‖ ≤ 8*excess c := by
  obtain ⟨χ,ψ,hχ,hψ,ht⟩ := hab.split hH
  have hh := cavg.norm_le (s:=univ) (f:=ψ) univ_nonempty (fun x _ => (hψ.unit x).le)
  simp only [ht,mul_right_comm (χ _) (ψ _)]
  rw [hab.factor (fun y => χ y * drift μ y) ψ,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans (hμ.simple hc hχ)

include hq he hc h in
lemma Quad.complex (ha : Control q c a) (hb : Control q c b)
    (hf : Control q c f) (hg : Control q c g) :
    ‖cavg univ (fun x => ((f (C x):ℂ)*g (D x)*a (A x))*b (B x)) - 1‖ ≤ excess c := by
  have hh (x) : ((f (C x):ℂ)*g (D x)*a (A x))*b (B x) =
      ((a (A x)*b (B x)*f (C x)*g (D x):ℝ):ℂ) := by
    simp only [Complex.ofReal_mul]
    ring
  simp only [hh,cavg.cast]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h.accurate hq he hc ha hb hf hg

def chunk (A B C D : Form G) (μ f g : G → ℝ) (x : G × G) :=
  drift μ (A x) * drift μ (B x) * (f (C x):ℂ) * g (D x)

include hq he hc hμ hH h in
theorem two_active (hf : Control q c f) (hg : Control q c g) :
    ‖cavg univ (fun x => H x * chunk A B C D μ f g x)‖ ≤ 64*excess c := by
  obtain ⟨χ,ψ,hχ,hψ,ht⟩ := h.ab.split hH
  let W (x : G × G) := (f (C x):ℂ) * g (D x)
  let P (x : G × G) := ψ (B x)*drift μ (B x)
  have hh (a : G → ℝ) (ha : Control q c a) :
      ‖cavg univ (fun x => W x * P x * (a (A x):ℂ)) - 0‖ ≤ 8*excess c := by
    rw [sub_zero]
    simp only [mul_right_comm (W _) (P _)]
    exact hμ.twist (u:=1) hψ B (fun x => W x * a (A x))
      (fun b hb => h.complex hq he hc ha hb hf hg)
  have hk (x) : H x * chunk A B C D μ f g x = W x * P x * (χ (A x) * drift μ (A x)) := by
    rw [ht,chunk]
    unfold W P
    ring
  simp_rw [hk]
  exact (hμ.twist hχ A _ hh).trans_eq (by ring)

end DC
end FourTerm
