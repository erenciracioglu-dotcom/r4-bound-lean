module

public import FourTermBound.DVDBRetain
public import FourTermBound.DVDBReg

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

structure First (a p : ℝ) (d : G → ℝ) (Z : Finset G) (T : G → ℝ) : Prop where
  live : Z.Nonempty
  cost : size (univ : Finset G) ≤ exp (100*a*p)*size Z
  cap : Capped T 1
  gain : exp (-2*p) ≤ av (fun x => d x * repeatAvg Z T (DB.passes a p) x)

lemma first (ha : 10^6 ≤ a) (hp : 1 ≤ p) (he : 0 < ε) (hs : ε ≤ 1/4)
    (ha' : 1 ≤ a*ε) (hf : ∀ x, 0 ≤ f x) (hh : ¬Coupled p ε f h) :
    ∃ (Z : Finset G) (T : G → ℝ), First a p (diff f ε h) Z T := by
  unfold Coupled at hh
  push Not at hh
  obtain ⟨T,hT,ht⟩ := hh
  obtain ⟨Z,hz,h₁,h₂⟩ := regularized ha hp ha' hT
  exact ⟨Z,T,hz,h₁,hT.cap,retained he.le hs hp hf hT ht.le h₂⟩

end DB
end FourTerm
