module

public import FourTermBound.DVDGCosts
public import FourTermBound.DVDGExtract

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

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b (firstCost b) (exp (-b)) t}
  {u : Pt t}

variable {R : Rule (DI.Sample.Path n J.n)}
  {T : OptionSet A J.n → DG.Series n} {hb : 100 ≤ b}

def complete (J : Box) (A : DI.Item) (g : Orbit n A.d A.k)
    (w : Pt n → ℝ) (hb : 100 ≤ b) (R : Rule (DI.Sample.Path n J.n))
    (T : OptionSet A J.n → DG.Series n) :=
  ∀ o ∈ choices A J hb, (T o).Small (b^180000) ∧
    (T o).Tracks R o.2 (tested A g w b o) (b^10000)

def usable (J : Box) (A : DI.Item) (g : Orbit n A.d A.k)
    (w : Pt n → ℝ) (hb : 100 ≤ b) (T : OptionSet A J.n → DG.Series n)
    (P : DI.Sample.Path n J.n) :=
  ∀ o ∈ choices A J hb, (T o).Covers o.2 (tested A g w b o) P (exp (-(noise b)))

def allFreq (J : Box) (A : DI.Item) (hb : 100 ≤ b) (T : OptionSet A J.n → DG.Series n) :=
  (choices A J hb).biUnion fun o => (T o).freq

lemma tested_input {w : Pt I.n → ℝ} (hw : Input I w)
    (g : Orbit I.n A.d A.k) (o : OptionSet A m) :
    DG.BoundedInput I (tested A g w b o) := by
  constructor
  · intro x
    rw [tested,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have ht := A.F.cap ((placed A.F (modeLog b) o.1 g).X x) ((placed A.F (modeLog b) o.1 g).Z x)
    rw [Orbit.test,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 (hw.1 _)).trans ht.2
  intro x hx
  rw [tested,hw.2 x hx,zero_mul,Complex.ofReal_zero]

theorem from_linear (h : DG.Linear D) (hi : 0 < I.n) (hd : (D:ℝ) ≤ b)
    (hr : Ranges I J N U b) {w : Pt I.n → ℝ} (hw : Input I w)
    (g : Orbit I.n A.d A.k) :
    ∃ T, complete J A g w hr.large (rule I J.n U) T := by
  have e (o : OptionSet A J.n) : ∃ T : DG.Series I.n, o ∈ choices A J hr.large →
      T.Small (b^180000) ∧ T.Tracks (rule I J.n U) o.2 (tested A g w b o) (b^10000) := by
    by_cases ho : o ∈ choices A J hr.large
    · have hs := option_fits (mode_budget hr.large)
        (whole_slice (hr.large.trans (mode_room hr.large)) J) ho
      obtain ⟨T,hT⟩ := h I J N U b hi hd hr o.2 hs _ (tested_input hw g o)
      exact ⟨T,fun _ => hT⟩
    exact ⟨⟨∅,0⟩,fun ht => (ho ht).elim⟩
  choose T hT using e
  exact ⟨T,hT⟩

end DH
end FourTerm
