module

public import FourTermBound.DVIntegral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Shifts
open Integral Grid
variable {α β : Type} [AddCommGroup α] {g h : α → ℝ} {t r u : ℝ}
  {s : Finset β} {f : β → α → ℝ}

def mean (g : α → ℝ) := (take (fun a => (g a:ℂ))).re
def bounded (g : α → ℝ) := ∃ r : ℝ, ∀ a, |g a| ≤ r

omit [AddCommGroup α] in
lemma bounded.finite (hg : bounded g) : Integral.finite (fun a => (g a:ℂ)) := by
  simpa only [bounded,Integral.finite,Complex.norm_real,Real.norm_eq_abs] using hg

lemma const (t : ℝ) : mean (fun _ : α => t) = t := by
  rw [mean,Integral.const,Complex.ofReal_re]

lemma sub (hg : bounded g) (hh : bounded h) :
    mean (fun x => g x-h x) = mean g-mean h := by
  simp only [mean,Complex.ofReal_sub,Integral.sub hg.finite hh.finite,Complex.sub_re]

lemma mul (r : ℝ) (hg : bounded g) :
    mean (fun x => r*g x) = r*mean g := by
  simp only [mean,Complex.ofReal_mul,Integral.mul (r:ℂ) hg.finite,Complex.re_ofReal_mul]

lemma mono (hg : bounded g) (hh : bounded h) (he : ∀ x, g x ≤ h x) : mean g ≤ mean h := by
  rw [← sub_nonneg,← sub hh hg]
  have ha := Integral.dom (finite.const (0:ℂ)) (hh.finite.sub hg.finite) (fun x => by
    simp only [norm_zero,Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (he x))
  simp only [mean,Complex.ofReal_sub]
  exact (norm_nonneg _).trans ha

lemma translate (hg : bounded g) (a : α) : mean (fun x => g (x+a)) = mean g := by
  exact congrArg Complex.re (Integral.translate hg.finite a)

lemma select (hg : bounded g) (h : t < mean g) : ∃ a, t < g a := by
  by_contra! hn
  exact h.not_ge ((mono hg (show bounded (fun _ : α => t) from ⟨_,fun _ => le_rfl⟩) hn).trans_eq
    (const t))

lemma lower (hg : bounded g) (h : ∀ x, t ≤ g x) : t ≤ mean g :=
  (const t).symm.le.trans (mono ⟨_,fun _ => le_rfl⟩ hg h)

lemma upper (hg : bounded g) (h : ∀ x, g x ≤ t) : mean g ≤ t :=
  (mono hg ⟨_,fun _ => le_rfl⟩ h).trans_eq (const t)

lemma mean_avg (hf : ∀ i ∈ s, bounded (f i)) :
    mean (fun a => avg s fun i => f i a) = avg s fun i => mean (f i) := by
  have ht := fun i hi => (hf i hi).finite
  simp only [mean,← cavg.cast]
  rw [← cavg.re]
  congr 1
  simp only [cavg,div_eq_mul_inv]
  rw [Integral.mul_right _ (finite.sum ht),Integral.sum ht]

lemma swap (hs : s.Nonempty) (hf : ∀ i ∈ s, ∀ a, |f i a| ≤ r)
    (w : β → α) (h : ∀ a, u ≤ avg s fun i => f i a)
    (ht : t < u) : ∃ a, t < avg s fun i => f i (a+w i) := by
  have hb : bounded (fun a => avg s fun i => f i a) :=
    ⟨r,fun a => avg.abs_le hs (fun i hi => hf i hi a)⟩
  have he := lower hb h
  apply select ⟨r,fun _ => avg.abs_le hs (fun i hi => hf i hi _)⟩
  rw [mean_avg (f:=fun i a => f i (a+w i)) (fun i hi => ⟨_,fun _ => hf i hi _⟩)]
  rw [mean_avg (f:=f) (fun i hi => ⟨_,hf i hi⟩)] at he
  exact (ht.trans_le he).trans_eq (avg.congr fun i hi =>
    (translate (g:=f i) ⟨_,hf i hi⟩ (w i)).symm)

end Shifts
end FourTerm
