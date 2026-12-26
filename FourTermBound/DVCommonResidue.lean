module

public import FourTermBound.DVPhysicalSection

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

variable (hm : q ∣ cover p w)

include hm in
lemma section_cover {x x' : Pt I.n} {m m' : Pt A.a} (hx : Matches (cover p w) x x')
    (hn : Matches (cover p w) m m') (Y : Vec I.n) (y : Vec A.a) :
    H.sectionValue V S R u v h Z W x Y m y = H.sectionValue V S R u v h Z W x' Y m' y := by
  have hg : W.g ∣ cover p w := W.divisor
  have hr : Matches W.g (W.sub x u v) (W.sub x' u v) :=
    fun l => (W.L l).mod_eval (DQ.args_mod (hx.mod hg) (Matches.same _ _) (Matches.same _ _))
  have ht : Matches W.g ((S.raw R).output (W.sub x u v) u v)
      ((S.raw R).output (W.sub x' u v) u v) :=
    fun l => ((S.raw R).P l).mod_eval (DQ.args_mod hr (Matches.same _ _) (Matches.same _ _))
  have hi : W.agree x m u v ↔ W.agree x' m' u v :=
    and_congr ((hx.mod S.divides).iff (Matches.same _ _)) (ht.iff (hn.mod hg))
  rw [sectionValue,sectionValue,hi,H.scan_mod V _ Y y (hx.mod hm) (hn.mod hm)]

lemma shared_mean {α : ℕ} {g : Pt α → ℝ} (hp : 0 < Q) (hc : DQ.Cyclic Q g)
    (hd : DQ.Cyclic (cover p w) g) :
    avg (DQ.cube α Q) g = avg (DQ.cube α (cover p w)) g := by
  have hs := Nat.mul_pos hp (cover_pos p w)
  exact (DQ.lift_avg hp hs (dvd_mul_right _ _) hc).symm.trans
    (DQ.lift_avg (cover_pos p w) hs (dvd_mul_left _ _) hd)

open DM.Joint

lemma common_mean {F : Pt I.n → Vec I.n → Pt A.a → Vec A.a → ℝ}
    (hp : 0 < Q)
    (hQ : ∀ {x x' m m'}, Matches Q x x' → Matches Q m m' → ∀ Y y, F x Y m y = F x' Y m' y)
    (hc : ∀ {x x' m m'}, Matches (cover p w) x x' → Matches (cover p w) m m' →
      ∀ Y y, F x Y m y = F x' Y m' y) :
    independentMean Q (exactMean A Q F) =
      independentMean (cover p w) (exactMean A (cover p w) F) := by
  apply integral_congr_ae
  filter_upwards with Y
  have h₀ : DQ.Cyclic Q (fun x => exactMean A Q F x Y) := by
    intro x x' hx
    exact avg.congr fun m _ => congrArg (fun g : Vec A.a → ℝ => ∫ z, g z)
      (funext (hQ hx (Matches.same _ m) Y))
  have h₁ : DQ.Cyclic (cover p w) (fun x => exactMean A Q F x Y) := by
    intro x x' hx
    exact avg.congr fun m _ => congrArg (fun g : Vec A.a → ℝ => ∫ z, g z)
      (funext (hc hx (Matches.same _ m) Y))
  rw [shared_mean hp h₀ h₁]
  apply avg.congr
  intro x _
  refine shared_mean (p:=p) (w:=w) (g:=fun m => ∫ z, F x Y m z) hp ?_ ?_
  · exact fun _ _ hm => congrArg (fun g : Vec A.a → ℝ => ∫ z, g z) (funext (hQ (Matches.same _ x) hm Y))
  exact fun _ _ hm => congrArg (fun g : Vec A.a → ℝ => ∫ z, g z) (funext (hc (Matches.same _ x) hm Y))
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
