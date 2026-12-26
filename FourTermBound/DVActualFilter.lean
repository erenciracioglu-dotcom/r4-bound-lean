module

public import FourTermBound.DVRetainedSection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

variable (V : Reader I.n d q (b^20000)) (a' : Axis A → ℤ)

open Segment
variable (S : Segment A b) (R : Drawn A) (s : Pt A.longs) (u : Pt A.small.n) (v : Pt A.large.n)

variable (h : RealSize p A.a) (Z : S.Smooth R (b^1800)) (W : DQ.Branch (S.raw R))
  {Y₁ Y₂ : Vec I.n} {y₁ y₂ : Vec A.a} {s₁ : ℝ}

variable {Q : ℕ} (h₁ : q ∣ Q) (h₂ : modulusOf S R W ∣ Q)
variable (he : b^60000 ≤ E p) (hu : u ∈ S.smallPart.support) (hv : v ∈ S.large.support)

variable (x₁ : Pt I.n)

include H
lemma match_prices :
    marked G (actualSheet A u v) (value U.C x₁-A.b) ↔
      Smoothing.linear A.O (height A x₁) = 0 ∧
      A.small.R.products u = Smoothing.linear A.small.H (height A x₁) ∧
      A.large.R.products v = Smoothing.linear A.large.H (height A x₁) := by
  rw [H.marked_read]
  constructor
  · rintro ⟨ho,he⟩
    exact ⟨ho,funext fun i => (he (.inr i)).symm,funext fun i => (he (.inl i)).symm⟩
  rintro ⟨ho,hs,hl⟩
  refine ⟨ho,?_⟩
  rintro (i|i)
  · exact (congrFun hl i).symm
  exact (congrFun hs i).symm

lemma price_marked :
    Segment.base A x₁ * price A x₁ u v =
      if marked G (actualSheet A u v) (value U.C x₁ - A.b) ∧ here A x₁ then
        Lottery.discreteScale A * DT.cutoff (normalizedError A x₁) else 0 := by
  rw [H.match_prices,Lottery.discreteScale,Fintype.prod_sum_type,Segment.base,Segment.price]
  have he : (∏ i, scale A (Sum.inl i)) = massFactor (DJ.squares A.large.N) := rfl
  have he' : (∏ i, scale A (Sum.inr i)) = massFactor (DJ.squares A.small.N) := rfl
  rw [he,he']
  by_cases ho : Smoothing.linear A.O (height A x₁) = 0
  · by_cases hs : A.small.R.products u = Smoothing.linear A.small.H (height A x₁)
    · by_cases hl : A.large.R.products v = Smoothing.linear A.large.H (height A x₁)
      · by_cases hh : here A x₁ <;> simp [ho,hs,hl,hh,massFactor]
        ring
      simp [hl]
    simp [hs]
  simp [ho]

include call hd ha

lemma observed_site {F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ}
    (hn : H.Narrow (actualSheet A u v) (F x₁ (FourTerm.normalized I x₁))) :
    H.observed (actualSheet A u v) F x₁ (FourTerm.normalized I x₁) (value U.C x₁ + -A.b) =
    Segment.base A x₁ * price A x₁ u v / A.μ *
      F x₁ (FourTerm.normalized I x₁) (Smoothing.linear A.deck (height A x₁))
        (mat A.row (normalizedError A x₁)) := by
  rw [observed,packet,← sub_eq_add_neg,H.price_marked]
  let z := value U.C x₁ - A.b
  have hv : U.W.mem z := center_inside (A:=A) call _
  have he : H.modPart z = Smoothing.linear A.deck (height A x₁) := H.deck_read _
  have he' : H.realPart z = mat A.row (normalizedError A x₁) := H.real_read call hd ha hv
  rw [← he,← he']
  by_cases hm : marked G (actualSheet A u v) z
  · by_cases ht : F x₁ (FourTerm.normalized I x₁) (H.modPart z) (H.realPart z) = 0
    · rw [ite_eq_left hm,ht,mul_zero,mul_zero]
    have hb (i) : |error A x₁ i| ≤ chartWidth (B p) w / 10 := H.packet_inner hn hv hm ht i
    have hi : here A x₁ := fun i => (hb i).trans (by linarith only [call.dm_prices.hv])
    have hf : DT.cutoff (normalizedError A x₁) = 1 := by
      apply cutoff_flat
      intro i
      rw [normalizedError,abs_div,abs_of_pos call.dm_prices.hv,div_le_iff₀ call.dm_prices.hv]
      linarith only [hb i,call.dm_prices.hv]
    rw [ite_eq_left hm,ite_eq_left (And.intro hm hi),hf]
    ring
  rw [ite_eq_right hm,ite_eq_right (not_and.mpr (fun h _ => hm h)),zero_div,zero_mul]
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
