module

public import FourTermBound.DVDFDiffuse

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

/-- Data after fixing the labels used in the regular tree and the
subsequent restriction of the path measure. -/
structure Link (Ω Ξ β α δ : Type) where
  μ : β → Measure α
  ν : β → Measure δ
  K : β → δ → Measure α
  m : Measure Ω
  n : Measure Ξ
  X : Ω → β → α
  Y : Ξ → β → δ
  z : β → α
  y : β → δ
  s : Finset β
  H : (k : ℕ) → (Fin k → β) → Prop
  r : ℕ

namespace Link
variable {P : Link Ω Ξ β α δ}

structure Fits (P : Link Ω Ξ β α δ) (B : ℝ) : Prop where
  site : Accuracy P.μ P.m P.X B
  path : Accuracy P.ν P.n P.Y B
  more : Close P.μ P.m P.X ⌊B^17⌋₊ (exp (-(B^19)))
  more' : Close P.ν P.n P.Y ⌊B^17⌋₊ (exp (-(B^19)))
  gain : ∀ i ∈ P.s, Contracts (P.μ i) (P.ν i) (P.K i) ((B^16)⁻¹)
  size : (P.r:ℝ) ≤ 2*B^16
  inj : ∀ k, legal P.s (P.H k)
  unique : ∀ k, Unique (P.H k)

def contribution (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ)
    (k : ℕ) (v : Fin k → β) :=
  if P.H k v then term P.μ P.ν P.K P.m P.X a P.n P.Y b P.z P.y v else 0

def rest (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) :=
  ∑ j ∈ range P.r, ∑ v, P.contribution a b (j+1) v

def pairing (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) :=
  mass P.m a * mass P.n b + P.rest a b

omit [DecidableEq β] in
lemma rest_abs (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    |P.rest a b| ≤ ∑ j ∈ range P.r, ∑ v, |P.contribution a b (j+1) v| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

theorem Fits.diffuse (h : Fits P B)
    (ha : Diffuse P.μ P.m P.X a P.s B) (hb : Diffuse P.ν P.n P.Y b P.s B) :
    |P.rest a b| ≤ 4*(B^2)⁻¹ := by
  apply (P.rest_abs a b).trans
  apply joined_price h.site.large h.size (f:=fun k => ∑ v, |P.contribution a b k v|)
  intro k _ hk
  have ht : (Fintype.card (Fin k):ℝ) ≤ 2*B^16 := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hk).trans h.size
  simpa only [contribution,Fintype.card_fin] using
    diffuse_level ha hb ht P.z P.y h.gain (h.inj k) (h.unique k)

end Link
end DF.Tensor
end FourTerm
