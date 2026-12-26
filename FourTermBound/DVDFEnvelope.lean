module

public import FourTermBound.DVDFIntegrateSite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

variable {s u : Finset β} {i : β}

theorem Coupled.from_sites (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) (hr : B^16 ≤ P.r)
    (ha : admissible P.m a) (hd : admissible P.m d) (hb : admissible P.n b)
    (hc : Budget B c l)
    (he : ∀ w, (∀ i ∈ t, w i ∈ (P.μ i).atoms) →
      Frame (P.cut t w y) B k ∧ (P.cut t w y).compare a d b c l ≤ C) :
    P.compare a d (focus P.ν P.Y t y b) c l ≤ C+5*exp (-(B^16)/4) := by
  let f w := P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) (focus P.ν P.Y t y b) c l
  have hw w (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) :
      f w ≤ P.density t w y*C+5*exp (-(B^16)/4) := by
    obtain ⟨hf,hs⟩ := he _ hw
    exact (h.compare_cut hp hn ht hk hw hy hf hr ha hd hb hc).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hs (h.density_nonneg ht hw hy)) _)
  have hh := envelope hp.full P.z hw (h.sum_site ht hy)
  simp only [f,compare,tot_sub,scale,h.site_pair hp.full ht] at hh
  exact hh

theorem Coupled.from_paths (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hr : B^16 ≤ P.r)
    (ha : admissible P.m a) (hd : admissible P.m d) (hb : admissible P.n b)
    (hc : Budget B c l)
    (he : ∀ y, (∀ i ∈ t, y i ∈ (P.ν i).atoms) →
      Frame (P.cut t w y) B k ∧ (P.cut t w y).compare a d b c l ≤ C) :
    P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) b c l ≤ C+5*exp (-(B^16)/4) := by
  let f y := P.compare (focus P.μ P.X t w a) (focus P.μ P.X t w d) (focus P.ν P.Y t y b) c l
  have hy y (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
      f y ≤ P.density t w y*C+5*exp (-(B^16)/4) := by
    obtain ⟨hf,hs⟩ := he _ hy
    exact (h.compare_cut hp hn ht hk hw hy hf hr ha hd hb hc).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hs (h.density_nonneg ht hw hy)) _)
  have hh := envelope hn P.y hy (h.sum_path ht hw)
  simp only [f,compare,tot_sub,scale,h.path_pair hn ht] at hh
  exact hh


end Link
end DF.Tensor
end FourTerm
