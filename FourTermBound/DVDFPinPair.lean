module

public import FourTermBound.DVDFSiteDiffuse
public import FourTermBound.DVDFRetained
public import FourTermBound.DVDFDiscarded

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

structure Frame (P : Link Ω Ξ β α δ) (B : ℝ) (j : ℕ) : Prop where
  site : Precision P.μ P.m P.X B j
  path : Precision P.ν P.n P.Y B j
  gain : ∀ i ∈ P.s, Contracts (P.μ i) (P.ν i) (P.K i) ((B^16)⁻¹)
  size : (P.r:ℝ) ≤ 2*B^16
  inj : ∀ k, legal P.s (P.H k)
  unique : ∀ k, Unique (P.H k)

omit [DecidableEq α] [DecidableEq δ] in
theorem Frame.fits (h : Frame P B j) : Fits P B :=
  ⟨h.site.accuracy,h.path.accuracy,h.site.more,h.path.more,h.gain,h.size,h.inj,h.unique⟩

def cut (P : Link Ω Ξ β α δ) (t : Finset β) (w : β → α) (y : β → δ) :
    Link Ω Ξ β α δ :=
  { P with
    μ := pin P.μ t w
    ν := pin P.ν t y
    m := restricted P.m P.μ P.X t w
    n := restricted P.n P.ν P.Y t y
    s := P.s \ t
    H := fun k v => P.H k v ∧ ∀ i, v i ∉ t }

theorem Frame.fix (h : Frame P B (j+1)) (ht : (t.card:ℝ) ≤ B^15)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
    Frame (P.cut t w y) B j := by
  refine ⟨h.site.fix ht hw,h.path.fix ht hy,?_,h.size,?_,?_⟩
  · intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    simp only [cut,pin,hn,ite_false]
    exact h.gain _ hs
  · intro k v hv
    obtain ⟨ha,hb⟩ := h.inj k v hv.1
    exact ⟨ha,fun i => mem_sdiff.mpr ⟨hb i,hv.2 i⟩⟩
  intro k v u hv hu
  exact h.unique k v u hv.1 hu.1


end Link
end DF.Tensor
end FourTerm
