module

public import FourTermBound.DVDFCompleteLeaf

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

omit [Fintype β] [DecidableEq δ] in
lemma focus_merge (hu : u ⊆ P.s \ t) (w z : β → α) (a : Ω → ℝ) :
    focus P.μ P.X u z (focus P.μ P.X t w a) = focus P.μ P.X (t ∪ u) (both t w z) a := by
  ext x
  simp only [focus,merge hu,mul_assoc]

theorem Initial.join (h : Initial P B) (hu : u ⊆ P.s \ t)
    (he : ∀ z, (∀ i ∈ u, z i ∈ (P.μ i).atoms) → P.goal a d b B c l (t ∪ u) (both t w z)) :
    P.goal a d b B c l t w := by
  have hh z (hz : ∀ i ∈ u, z i ∈ (P.μ i).atoms) :
      P.compare (focus P.μ P.X u z (focus P.μ P.X t w a))
        (focus P.μ P.X u z (focus P.μ P.X t w d)) b c l ≤ exp (-(8*B)) := by
    rw [focus_merge hu,focus_merge hu]
    exact he z hz
  have hp := on_atoms P.μ u hh P.z
  simp only [compare,tot_sub,scale,h.joint.site_pair h.site.full (hu.trans sdiff_subset),
    constant (μ:=P.μ) (fun i => (h.site.full i).unit)] at hp
  exact hp

omit [Fintype β] [DecidableEq α] [DecidableEq δ] in
lemma both_valid (hu : u ⊆ P.s \ t) (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms)
    {z : β → α} (hz : ∀ i ∈ u, z i ∈ (P.μ i).atoms) :
    ∀ i ∈ t ∪ u, both t w z i ∈ (P.μ i).atoms := by
  intro i hi
  rcases mem_union.mp hi with hh|hh
  · rw [both,ite_eq_left hh]
    exact hw i hh
  rw [both,ite_eq_right (mem_sdiff.mp (hu hh)).2]
  exact hz i hh

theorem Initial.root (h : Initial P B) (ht : t ⊆ P.s)
    (he : ∀ w, (∀ i ∈ t, w i ∈ (P.μ i).atoms) → P.goal a d b B c l t w) :
    P.compare a d b c l ≤ exp (-(8*B)) := by
  have hh := h.join (t:=∅) (w:=P.z) (u:=t) (a:=a) (d:=d) (b:=b) (c:=c) (l:=l)
    (by simpa using ht) (fun z hz => by
      simpa only [empty_union,show both ∅ P.z z = z by ext i; simp [both]] using he z hz)
  have hh' (g : Ω → ℝ) : focus P.μ P.X ∅ P.z g = g := by
    ext x
    simp only [focus,cylinder,prod_empty,mul_one]
  simpa only [goal,hh'] using hh


end Link
end DF.Tensor
end FourTerm
