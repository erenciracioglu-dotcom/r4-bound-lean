module

public import FourTermBound.DVClipModel
public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop} {n k : ℕ}

open scoped ComplexConjugate
variable {P : (α → ℂ) → Prop} {u : α → ℂ}

def oriented (P : (α → ℂ) → Prop) (a : α → ℝ) :=
  ∃ (u : α → ℂ) (z : ℂ), P u ∧ ‖z‖ = 1 ∧ a = fun x => (z*u x).re

lemma rotate {w : ℂ} (hw : 0 < ‖w‖) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*w).re = ‖w‖ := by
  refine ⟨conj w/(‖w‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
      RCLike.norm_conj,div_self hw.ne']
  · rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.div_ofReal_re,Complex.ofReal_re]
    field_simp

def correlation (s : Finset α) (u : α → ℂ) (H : α → ℝ) :=
  ‖cavg s (fun x => u x*(H x:ℂ))‖

lemma oriented_score (s : Finset α) (H : α → ℝ) (z : ℂ) (u : α → ℂ) :
    avg s (fun x => (z*u x).re*H x) = (z*cavg s (fun x => u x*(H x:ℂ))).re := by
  rw [← cavg.mul,cavg.re]
  simp only [← mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem detects_of_complex (ht : 0 < θ)
    (hun : ∀ H, (∀ x ∈ s, |H x| ≤ M) → ¬Good H →
      ∃ u, P u ∧ (∀ x ∈ s, ‖u x‖ ≤ 1) ∧ θ ≤ correlation s u H) :
    Detects s M θ (oriented P) Good := by
  intro H hH hbad
  obtain ⟨u,hu,hb,hc⟩ := hun H hH hbad
  obtain ⟨z,hz,he⟩ := rotate (ht.trans_le hc)
  refine ⟨fun x => (z*u x).re,⟨u,z,hu,hz,rfl⟩,?_,?_⟩
  · intro x hx
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,hz,one_mul]
    exact hb x hx
  · rw [oriented_score,he]
    exact hc

def Quiet (s : Finset α) (P : (α → ℂ) → Prop) (θ : ℝ) (H : α → ℝ) :=
  ∀ u, P u → correlation s u H ≤ θ

theorem local_model (hs : s.Nonempty) (hm : 0 < M) (ht : 0 < θ)
    (hp : ∀ u, P u → ∀ x ∈ s, ‖u x‖ ≤ 1) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    Nonempty (Model s M θ (oriented P) (Quiet s P θ) f) := by
  apply decompose hs hm ht _ hf
  apply detects_of_complex ht
  intro H _ hq
  unfold Quiet at hq
  push Not at hq
  obtain ⟨u,hu,hv⟩ := hq
  exact ⟨u,hu,hp u hu,hv.le⟩

end DP
end FourTerm
