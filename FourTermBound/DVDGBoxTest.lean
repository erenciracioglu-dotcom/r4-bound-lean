module

public import FourTermBound.DVDGSeparable
public import FourTermBound.DVDGThreePairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G] {C : Pairing G} {f : G → ℂ}
  {α β : Type} {s q p : Finset α} {t : Finset β} {v : β → α → G}
  {δ μ θ L M N ε η ρ : ℝ}

def Derived (a : α → α → α → ℂ) (L δ : ℝ) :=
  ∀ i j, Separable (fun z y => a z y i * conj (a z y j)) L δ

lemma outer_square (s q p : Finset α) (hs : s.Nonempty) (hq : q.Nonempty)
    (R : α → α → α → ℂ) :
    ‖cavg s (fun z => cavg q fun y => cavg p (R z y))‖^2 ≤
    avg p (fun i => avg p fun j =>
      ‖cavg s (fun z => cavg q fun y => R z y i * conj (R z y j))‖) := by
  apply (second_c hs _).trans
  apply (avg.mono (fun _ _ => second_c hq _)).trans
  simp only [cavg.square]
  have he (z : α) := swap_three q p
    (fun y i j => (R z y i * conj (R z y j)).re)
  simp only [he]
  rw [swap_three]
  apply avg.mono
  intro i _
  apply avg.mono
  intro j _
  simp only [← cavg.re]
  exact Complex.re_le_norm _

def fee (δ L η x : ℝ) := δ + L*(η+η⁻¹*x)

lemma fee_avg (hs : s.Nonempty) (δ L η : ℝ) (a : α → ℝ) :
    avg s (fun i => fee δ L η (a i)) = fee δ L η (avg s a) := by
  simp only [fee,avg.add,avg.mul,avg.const hs]

omit [Fintype G] in
theorem Derived.test {a : α → α → α → ℂ} (ha : Derived a L δ)
    (hs : s.Nonempty) (hq : q.Nonempty) (hp : p.Nonempty) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u w b : α → G) (x : G) (hη : 0 < η) :
    ‖cavg s (fun z => cavg q fun y => cavg p fun i =>
      f (x+u z+w y+b i) * a z y i)‖^2 ≤
    fee δ L η (cuboid s q p u w b f x) := by
  apply (outer_square s q p hs hq _).trans
  unfold cuboid
  rw [← fee_avg hp]
  apply avg.mono
  intro i _
  rw [← fee_avg hp]
  apply avg.mono
  intro j _
  apply le_trans _ ((ha i j).bound hs hq (diff_cap hf (b i-b j)) u w (x+b j) hη)
  apply le_of_eq
  apply congrArg norm
  apply cavg.congr
  intro z _
  apply cavg.congr
  intro y _
  rw [diff,map_mul,show x+b j+u z+w y+(b i-b j) = x+u z+w y+b i by abel,
    show x+b j+u z+w y = x+u z+w y+b j by abel]
  ring

end DG
end FourTerm
