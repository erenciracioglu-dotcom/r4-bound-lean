module

public import FourTermBound.DVRowSection
public import FourTermBound.DVStackedSolution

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

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

namespace Stacked
variable {X : Line J.n d} {Y : Line J.n f}

def stack (X : Line n d) (Y : Line n f) : Line n (d+f) where
  toFun y := Fin.append (X y) (Y y)
  map_zero' := by
    ext i
    cases i using Fin.addCases <;> simp
  map_add' x y := by
    ext i
    cases i using Fin.addCases <;> simp

def takeLine (idx : Fin f → Fin d) (X : Line n d) : Line n f where
  toFun y i := X y (idx i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma take_slow (idx : Fin f → Fin d) (h : Slow J L X) : Slow J L (takeLine idx X) :=
  fun y hy i => h y hy (idx i)

lemma take_rat (idx : Fin f → Fin d) (h : RationalAt L X) : RationalAt L (takeLine idx X) := by
  obtain ⟨q,hq,hb,U,hu,he⟩ := h
  exact ⟨q,hq,hb,fun y i => U y (idx i),fun y => funext fun i => congrFun (hu y) (idx i),
    fun l x y e i => he l x y e (idx i)⟩

lemma stack_slow (hx : Slow J L X) (hy : Slow J L Y) : Slow J L (stack X Y) := by
  intro y h i
  change |Fin.append (X y) (Y y) i| ≤ _
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hx y h i
  | right i => rw [Fin.append_right]; exact hy y h i

lemma stack_rat (hx : RationalAt L X) (hy : RationalAt L Y) :
    RationalAt (L+L) (stack X Y) := by
  obtain ⟨q,hq,hb,⟨U,hu,he⟩,V,hv,ha⟩ := hx.together hy
  refine ⟨q,hq,hb,fun y => Fin.append (U y) (V y),fun y => ?_,fun l x y e i => ?_⟩
  · change Fin.append (X y) (Y y) = _
    rw [hu,hv]
    ext i
    cases i using Fin.addCases <;> simp [frac]
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact he l x y e i
  | right i => simp only [Fin.append_right]; exact ha l x y e i

def flatten (r : Eqn d f) : Pt (d+f) := Fin.append r.1 r.2

lemma eval_pair (r : Eqn d f) (v : Vec (d+f)) :
    rowValue (flatten r) v =
      rowValue r.1 (fun i => v (Fin.castAdd f i)) + rowValue r.2 (fun i => v (Fin.natAdd d i)) := by
  simp only [rowValue,Fin.sum_univ_add,flatten,Fin.append_left,Fin.append_right]

lemma bounded (h : lowRows R L) (r) (hr : r ∈ R) :
    smallRow (flatten r) (exp L) := by
  intro i
  unfold flatten
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (h r hr).1 i
  | right i => rw [Fin.append_right]; exact (h r hr).2 i

end Stacked

end DH
end FourTerm
