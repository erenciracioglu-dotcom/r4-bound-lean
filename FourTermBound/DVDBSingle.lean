module

public import FourTermBound.DVDBMany
public import FourTermBound.DVDBReduction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

variable {d : G → ℝ} {Ω : Finset (CharG G)}

variable {ι : Type} [Fintype ι] {W : G → ℝ} {η ρ : ℝ}

open DG DI.Sample
variable {J : Box} {D : ℕ} {H R : ℝ}

/-- An individually resolved frequency has weights of total mass at
most one, of which all but a small error lies on pieces with controlled
variation. The family and its envelopes are fixed over all shifts. -/
def Single (D : ℕ) (t ε p : ℝ) (J : Box) (f : Residue J → ℝ) :=
  ∃ a b v : ℝ, 10^6 ≤ a ∧ 1 ≤ a*ε ∧ floorPrice ε ≤ b ∧
    16*p ≤ v ∧ 4*DC.price b v ≤ localCost D t ∧
    ∃ (ι : Type) (_ : Fintype ι) (F : Family (Residue J) ι),
      F.cost^(slots a p) ≤ exp (v/2) ∧ (∀ i, Capped (F.right i) 1) ∧
      (∀ i : Fin (slots a p) → ι, Focus.Mask D t (DC.price b v) (Focus.height ε v) J
        (fun x => ∏ j, F.left (i j) x)) ∧
      Most (exp (-2*p)) (F.Resolves a p ε f)

lemma Single.families {f : Residue J → ℝ} (h : Single D t ε p J f)
    (he : 0 < ε) (hs : ε ≤ 1/4) (hp : 1 ≤ p) (hf : Capped f (exp p)) :
    Families D t ε p J f := by
  obtain ⟨a,b,v,ha,ha',hb,hv,hp',ι,hι,F,hc,hr,hm,hf'⟩ := h
  refine ⟨b,v,hb,hv,hp',_,inferInstance,F.power (slots a p),⟨?_,fun i =>
    ⟨hm i,Family.right_power hr i⟩⟩,?_⟩
  · rwa [Family.cost_power]
  exact hf'.weaken fun _ hh => Family.recover ha hp he hs ha' hf hh

def SingleInput (D : ℕ) (R H ε : ℝ) : Prop :=
  ∀ {J : Box} {N : ℕ}, Sides J N → (∀ i, D ≤ J.H i) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ f : Residue J → ℝ, Capped f (exp (DC.length t)) →
      Single D t ε (DC.fee R H t) J f

theorem SingleInput.pairs (h : SingleInput D R H ε) (hh : 2 ≤ H) (ha : 4 ≤ R)
    (hd : 100 ≤ D) (hc : DC.charge R H ≤ D)
    (he : 0 < ε) (hs : ε ≤ 1/4) : DC.PairInput D R H ε := by
  apply pair_input hh ha hd hc he hs
  intro J N hj hi t ht hs' f hf
  have hh' := DC.enough hh ha hd hc t
  exact (h hj hi t ht hs' f hf).families he hs (by linarith only [hh'.price_low])
    ⟨hf.1,fun x => (hf.2 x).trans (exp_monotone hh'.length)⟩
end DB
end FourTerm
