module

public import FourTermBound.DVDFPrecision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}

variable {B : Finset (Pt n)}

variable {M : Finset ℕ}


def approx (B : Finset (Pt n)) (M : Finset ℕ) (f : Pt n → ℝ) (x : Pt n) :=
  (project B (frequencies n M) (fun z => (f z:ℂ)) x).re

variable {f : Pt n → ℝ}

lemma difference (B : Finset (Pt n)) (M : Finset ℕ) (f : Pt n → ℝ) (x : Pt n) :
    f x - approx B M f x =
      (residual B (frequencies n M) (fun z => (f z:ℂ)) x).re := by
  rw [residual,Complex.sub_re,Complex.ofReal_re,approx]

lemma Moduli.gram (h : Moduli b M) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
    (hv : V.step = 1) (hl : V.box.Long (b^22-700*b)) :
    Gram V.support (frequencies n M) (exp (-(b^21))) := by
  have he := almost (h.range _) (exp_pos _).le (narrow hb) hv (large_sides hb hl)
  exact ⟨he.present,he.unit,fun _ hs _ ht hne =>
    (he.cross _ hs _ ht hne).trans (accuracy_loss hb hn),(exp_pos _).le⟩

lemma real_cap (hf : ∀ x ∈ B, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x ∈ B, ‖(f x:ℂ)‖ ≤ 1 := by
  intro x hx
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x hx).1]
  exact (hf x hx).2

variable (h : Moduli b M) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
  (hv : V.step = 1) (hl : V.box.Long (b^22-700*b))
  (hf : ∀ x ∈ V.support, 0 ≤ f x ∧ f x ≤ 1)
include h hb hn hv hl hf

lemma Moduli.cost :
    avg V.support (fun x => (f x - approx V.support M f x)^2) ≤ 10 := by
  have hc := h.count hb hn
  have he := small_both hb (Nat.cast_nonneg _) hc (Nat.cast_nonneg _) hc
  simp_rw [difference]
  exact ((h.gram hb hn hv hl).cost (real_cap hf)).trans
    (by linarith only [he,R_small hb])

lemma Moduli.cap (hx : x ∈ V.support) : |approx V.support M f x| ≤ exp (b^20) :=
  (Complex.abs_re_le_norm _).trans
    (((h.gram hb hn hv hl).sup (real_cap hf) hx).trans (h.count hb hn))

lemma Moduli.cancel (hq : 0 < q) (ht : q ≤ DG.level (100*b)) (x : Pt n) :
    |avg (selected V.support q x) (fun y => f y - approx V.support M f y)| ≤ exp (-(50*b)) := by
  have hu : (q:ℝ)^n ≤ exp (b^20) := by
    apply (power_count hb hn (h.bound q (h.upto q hq ht))).trans
    exact exp_monotone (pow_le_pow_right₀ (by linarith only [hb]) (by decide))
  have hh : (q:ℝ)^n*exp (-(b^21)) ≤ 1/2 := by
    have h₁ : 1 ≤ exp (b^20) := one_le_exp (by positivity)
    have h₂ := small_both hb (by positivity) hu (by norm_num) h₁
    linarith only [h₂,R_small hb]
  simp_rw [difference]
  exact ((h.gram hb hn hv hl).conditional (h.cover hq ht) hq x (real_cap hf) hh).trans
    (small_both hb (by positivity) hu (by positivity) (h.count hb hn))

end DF.Fourier
end FourTerm
