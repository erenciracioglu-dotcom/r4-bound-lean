module

public import FourTermBound.DVFormExtension
public import FourTermBound.DVRightMerge
public import FourTermBound.DVProductGrowth
public import FourTermBound.DVDHChoose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Smoothing
variable {W : Signal.Coordinates F H₀ J.sites b B r t}
  {g : Orbit n d k} {P : DI.Sample.Path n J.n} {K₀ : Vec t →ₗ[ℝ] Signal.Pair d k}
  {a : Fin t → Pt J.n → ℝ} (T : ∀ j, Phase.Parts J L (a j)) (S : DK.Frame t)
  {c : Vec t}

/-- The initial relation has one fixed ambient orbit and one fixed
matrix of inserted directions. Only the sampled left values are bounded. -/
structure Shape (W : Signal.Coordinates F H₀ J.sites b B r t)
    (g : Orbit n d k) (P : DI.Sample.Path n J.n) (K₀ : Vec t →ₗ[ℝ] Signal.Pair d k) : Prop where
  poly : ∃ E : Orbit J.n d k, ∀ y, W.e y = pointAt E y
  fixed : ∀ y, (W.direction y).J = K₀
  value : ∀ y, W.g y = pointAt g (site P y)
  small : ∀ y ∈ J.sites, Phase.InRange (W.e y) B
  denom : (W.q:ℝ) ≤ exp B
  residue : ∀ t' x y, Matches t' x y → Matches t' (W.U x) (W.U y) ∧ Matches t' (W.V x) (W.V y)

structure Margin (W : Signal.Coordinates F H₀ J.sites b B r t)
    (S : DK.Frame t) (L H : ℝ) : Prop where
  large : 100 ≤ L
  size : (t:ℝ) ≤ L
  axes : (J.n:ℝ) ≤ L
  good : S.good L
  room : 8*(B + Phase.overhead t L) ≤ H

variable {S}
lemma left_values (h : Shape W g P K₀) (hm : Margin W S L H)
    (hc : Bounded c 1) {y : Pt J.n} (hy : y ∈ J.sites) :
    let p := F.G.prod (W.e y) ((W.direction y).J (Phase.slowLift T S y+c))
    Bounded p.1 (exp H/4) ∧ Bounded p.2 (exp H/4) := by
  have hp : 0 ≤ Phase.overhead t L := by
    have hl := hm.large
    unfold Phase.overhead
    positivity
  obtain ⟨h₁,h₂⟩ := W.size y hy _ _ (exp_pos _).le
    (Phase.slow_cap T hm.large hm.size hm.axes hm.good hy hc)
  have hv : B ≤ B+Phase.overhead t L := le_add_of_nonneg_right hp
  apply Phase.growth W.data (W.high.trans hv) hm.room ((h.small y hy).expand hv)
  rw [Phase.InRange,exp_add]
  exact ⟨h₁,h₂⟩

lemma right_size (h : Shape W g P K₀) (hm : Margin W S L H) :
    ((Phase.denom T S * W.q:ℕ):ℝ) ≤ exp H := by
  rw [Nat.cast_mul]
  have hp : 0 ≤ Phase.overhead t L := by
    have hl := hm.large
    unfold Phase.overhead
    positivity
  apply (mul_le_mul (Phase.denom_cap T hm.large hm.size hm.good)
    h.denom (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hm.room,W.big,W.high,hp]

end DH
end FourTerm
