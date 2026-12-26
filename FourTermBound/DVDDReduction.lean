module

public import FourTermBound.DVDDFitBound
public import FourTermBound.DVDDTwoScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {l : ℕ} {K : ℝ}

/-- The geometric statements at both cutoffs, used without
any correlation or coefficient data. -/
def Geometry (D : ℕ) : Prop :=
  ∀ (J : Box) (N : ℕ) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b →
    Sides J N → b^200000 ≤ log N →
    ∀ (d : ℕ) (X : Line J.n d), (d:ℝ) ≤ b^290 →
    ∃ (U V : Submodule ℝ (Twin J.n d)) (l : ℕ),
      V ≤ U ∧ VerticalGenerators U (b^900) ∧ Short J X V (b^910) ∧
      Nonempty (Sections J X V (b^1240)) ∧ (l:ℝ) ≤ b^291 ∧
      Nonempty (Coordinates J X U l (b^300) (b^610))

/-- Pairwise polar approximation, including a repeated column. -/
def PairEstimate (D : ℕ) : Prop :=
  ∀ (J : Box) (N : ℕ) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b →
    Sides J N → b^200000 ≤ log N →
    ∀ (d : ℕ) (G : Law d 1) (X : Line J.n d) (c : Vec d)
      (Z : Pt J.n → ℝ) (φ : Vec d → ℂ),
      (d:ℝ) ≤ b^290 → LowLaw G (b^292) → Quadratic Z → Amplitude φ (b^292) →
      exp (-(b^291)) ≤ ‖cavg J.sites (fun y => reading φ G (X y+c) (Z y))‖ →
      ∀ P, Polar G X Z P → Entries J X P (b^300) (b^299)

attribute [local irreducible] npowRec in
lemma fit_price (hb : 100 ≤ b) (hl : (l:ℝ) ≤ b^291) :
    (l:ℝ)*(l*b^299)+(b^610+b^610) ≤ b^900 ∧ b^299+4*b^610 ≤ b^900 := by
  have hp : 1 ≤ b := by linarith only [hb]
  have h₁ : (l:ℝ)*(l*b^299) ≤ b^881 := by
    apply (mul_le_mul hl (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ b^299))
      (by positivity) (by positivity)).trans
    rw [← pow_add,← pow_add]
  have h₂ : b^299 ≤ b^610 := pow_le_pow_right₀ hp (by decide)
  have h₃ : b^610 ≤ b^881 := pow_le_pow_right₀ hp (by decide)
  have h₄ := DG.power_room hb (by decide : 881 < 900)
  have h₅ : 0 ≤ b^881 := by positivity
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

theorem Geometry.scales (hg : Geometry D) (he : PairEstimate D) : TwoScales D := by
  intro J N b hb hd hs hl d G X c Z φ hh hG hz hφ hv P hp
  obtain ⟨U,V,l,hle,hU,hV,hS,hdim,⟨E⟩⟩ := hg J N b hb hd hs hl d X hh
  have ht := he J N b hb hd hs hl d G X c Z φ hh hG hz hφ hv P hp
  obtain ⟨hc,ha⟩ := fit_price hb hdim
  have hx : (l:ℝ) ≤ b^610 :=
    hdim.trans (pow_le_pow_right₀ (by linarith only [hb]) (by decide))
  obtain ⟨F,q,hq⟩ := E.assemble ht hp.symm hx hc ha
  exact ⟨U,V,F,q,hle,hU,hV,hS,hq⟩

end DD
end FourTerm
