module

public import FourTermBound.DVDBPower
public import FourTermBound.DVDBSlots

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

namespace Family
variable {P' : Family G ι} {z : ι → ℝ} {q : ι → G → ℝ}

def Resolves (F : Family G ι) (a p ε : ℝ) (f : G → ℝ) (h : G) :=
  ∀ χ, significant a p (diff f ε h) χ ∨ χ = 1 →
    F.Represents h (allowance (slots a p) p) (precision a p) χ

lemma single_to_many (hp : 1 ≤ p) (hw : Witness a p (diff f ε h) Γ W)
    (hr : P'.Resolves a p ε f h) :
    (P'.power (slots a p)).Approx p h W := by
  obtain ⟨v,hv,hl⟩ := fill hw.count
  have hi (j) : P'.Represents h (allowance (slots a p) p) (precision a p) (v j) :=
    hr _ ((hv j).imp_left (hw.strong _))
  unfold Represents at hi
  choose z q hf hq using hi
  obtain ⟨h₁,h₂,h₃⟩ := allowance_bounds hp (slots a p)
  apply approx_of_fit hp hw (Fit.power_fit h₁ h₂ h₃ hf)
  intro i x y hx hy χ hχ
  obtain ⟨j,rfl⟩ := hl χ hχ
  exact hq j (i j) x y
    (positive_factor (fun k => ((hf k).valid (i k) x).1) hx j)
    (positive_factor (fun k => ((hf k).valid (i k) y).1) hy j)

lemma recover (ha : 10^6 ≤ a) (hp : 1 ≤ p) (he : 0 < ε) (hs : ε ≤ 1/4)
    (ha' : 1 ≤ a*ε) (hf : Capped f (exp p)) (hr : P'.Resolves a p ε f h) :
    (P'.power (slots a p)).recovers f ε p h := by
  intro hh
  obtain ⟨Γ,W,hw⟩ := witness ha hp he hs ha' hf hh
  exact ⟨W,single_to_many hp hw hr,hw.gain⟩

end Family
end DB
end FourTerm
