module

public import FourTermBound.DVDFIntegrate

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

omit [Fintype β] in
lemma Coupled.site_term (h : Coupled P) (hm : ∀ i, Full (P.μ i)) (ht : t ⊆ P.s)
    (u : Finset β) (a : Ω → ℝ) (b : Ξ → ℝ) :
    total P.μ t (fun w => P.localTerm u (focus P.μ P.X t w a) b) P.z =
      P.localTerm u a b := by
  let f x := mass P.n (fun q => b q * P.inside u (P.X x) (P.Y q))
  change total P.μ t (fun w => mass P.m fun x =>
    a x*cylinder P.μ P.X t w x*f x) P.z = mass P.m (fun x => a x*f x)
  rw [total_mass _ _ _ (fun x w => a x*cylinder P.μ P.X t w x*f x)]
  apply equality
  intro x hx
  rw [tot_right,scale,unit_cylinder hm (fun i hi => h.sites x hx i (ht hi)),mul_one]

omit [Fintype β] in
lemma Coupled.path_term (h : Coupled P) (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s)
    (u : Finset β) (a : Ω → ℝ) (b : Ξ → ℝ) :
    total P.ν t (fun y => P.localTerm u a (focus P.ν P.Y t y b)) P.y =
      P.localTerm u a b := by
  let f x q := P.inside u (P.X x) (P.Y q)
  let g x q y := b q*cylinder P.ν P.Y t y q*f x q
  change total P.ν t (fun y => mass P.m fun x =>
    a x*mass P.n (fun q => g x q y)) P.y = mass P.m (fun x => a x*mass P.n (fun q => b q*f x q))
  rw [total_mass _ _ _ (fun x y => a x*mass P.n (fun q => g x q y))]
  apply equality
  intro x _
  rw [scale,total_mass _ _ _ (g x)]
  congr 1
  apply equality
  intro q hq
  unfold g
  rw [tot_right,scale,unit_cylinder hn (fun i hi => h.paths q hq i (ht hi)),mul_one]

lemma Coupled.site_pair (h : Coupled P) (hm : ∀ i, Full (P.μ i)) (ht : t ⊆ P.s)
    (a : Ω → ℝ) (b : Ξ → ℝ) :
    total P.μ t (fun w => P.pairing (focus P.μ P.X t w a) b) P.z = P.pairing a b := by
  simp_rw [h.lists.pair]
  rw [linear _ _ _ (fun u w => P.localTerm u (focus P.μ P.X t w a) b)]
  exact sum_congr rfl fun u _ => h.site_term hm ht u a b

lemma Coupled.path_pair (h : Coupled P) (hn : ∀ i, Full (P.ν i)) (ht : t ⊆ P.s)
    (a : Ω → ℝ) (b : Ξ → ℝ) :
    total P.ν t (fun y => P.pairing a (focus P.ν P.Y t y b)) P.y = P.pairing a b := by
  simp_rw [h.lists.pair]
  rw [linear _ _ _ (fun u y => P.localTerm u a (focus P.ν P.Y t y b))]
  exact sum_congr rfl fun u _ => h.path_term hn ht u a b


end Link
end DF.Tensor
end FourTerm
