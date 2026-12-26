module

public import FourTermBound.DVDFReadSite
public import FourTermBound.DVDFCoarsen

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

def measured (V : Progressions n) (L : β → ℕ) (t : Finset β) (w : β → Pt n)
    (u : Finset β) (y : β → Pt n) (f : Pt n → ℝ) :=
  amount (pin (sites n L) t w)
    (restricted (uniform V.box.sites) (sites n L) (observation L) t w)
    (observation L) f u y

lemma Family.later (h : Family L (scalarCost b)) (hb : 100 ≤ b)
    (hp : Encodes L t w p) (hc : Local V b c l a d (ask L (scalarCost b) s) (period L t) p)
    (hu : u ⊆ s \ t) (hk : u.card ≤ allowance (scalarCost b))
    (hy : ∀ i ∈ u, y i ∈ (pin (sites n L) t w i).atoms) :
    ∃ A R : ℝ, Caps b c l (mean V d (period L t) p) A R ∧
      measured V L t w u y (weight V a) = A*measured V L t w u y (fun _ => 1) ∧
      measured V L t w u y (weight V d) = R*measured V L t w u y (fun _ => 1) := by
  have hz i (hi : i ∈ u) : y i ∈ cube n (L i) := by
    have he := hy i hi
    rw [pin,ite_eq_right (mem_sdiff.mp (hu hi)).2] at he
    exact he
  obtain ⟨o,ho,he⟩ := h.extend hp hu hz
  have hl := hc.later _ (h.allowed hb hu hk) o ho
  rw [← period_union L hu] at hl
  refine ⟨_,_,hl,?_,?_⟩ <;> unfold measured <;> rw [pin_amount hu,pin_amount hu]
  · exact h.site_mean he V a
  exact h.site_mean he V d

lemma Family.bench (h : Family L (scalarCost b)) (hb : 100 ≤ b)
    (hp : Encodes L t w p) (hc : Local V b c l a d (ask L (scalarCost b) s) (period L t) p)
    (ha : admissible (uniform V.box.sites) (weight V a))
    (hd : admissible (uniform V.box.sites) (weight V d)) :
    Bench (pin (sites n L) t w)
      (restricted (uniform V.box.sites) (sites n L) (observation L) t w)
      (observation L) (weight V a) (weight V d) (s \ t) (scalarCost b) c l
      (mean V d (period L t) p) := by
  have hn (u : Finset β) (y : β → Pt n) : 0 ≤ measured V L t w u y (fun _ => 1) :=
    positive _ _ _ _ _
  refine ⟨ha,hd,hc.now.ref,?_,?_,?_⟩
  · intro u hu hk y hy
    obtain ⟨A,R,he,hA,_⟩ := h.later hb hp hc hu hk hy
    exact hA.le.trans (mul_le_mul_of_nonneg_right he.small (hn _ _))
  · intro u hu hk y hy
    obtain ⟨A,R,he,_,hR⟩ := h.later hb hp hc hu hk hy
    exact hR.le.trans (mul_le_mul_of_nonneg_right he.below (hn _ _))
  intro u hu hk y hy
  obtain ⟨A,R,he,hA,hR⟩ := h.later hb hp hc hu
    (show u.card ≤ allowance (scalarCost b) from by unfold allowance; omega) hy
  have hz := mul_le_mul_of_nonneg_right he.signed (hn u y)
  rw [sub_mul,mul_assoc ((1+c)*l),← hA,← hR] at hz
  exact hz


end DF.Residues
end FourTerm
