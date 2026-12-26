module

public import FourTermBound.DVMaskAction
public import FourTermBound.DVInputMean
public import FourTermBound.DVAnchor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


namespace RealAxes
variable (S : RealAxes W γ)

open MeasureTheory FiberSum.Split
open scoped ENNReal

variable [Fintype γ] [DecidableEq γ]
  {σ : Type} {D : ℕ} {b : ℝ} {c : Vec d}
  {M : Matrix γ γ ℝ} {f : γ → (Mono n → ℝ) → ℝ} {g : γ → (Pos j → ℝ) → ℝ}
  {X : σ → Mono n × γ → ℝ} {wt : σ → ℝ≥0∞} {Y : Table n j}
  {F : Space W (Var n) → ℝ}

open FiberSum.Cover.Block

def atConstant {R : Type} [Zero R] (n : ℕ) (u : γ → R) (p : Mono n × γ) :=
  if p.1 = mon none none then u p.2 else 0

omit [DecidableEq γ] in
lemma act_constant (u : γ → ℝ) :
    action M (atConstant n u) = atConstant n (M.mulVec u) := by
  funext p
  by_cases he : p.1 = mon none none
  · simp only [action,atConstant,he,ite_true]
    rfl
  simp [action,atConstant,he]

omit [DecidableEq γ] [Fintype γ] in
lemma at_plus (u v : γ → ℝ) :
    atConstant n (u+v) = atConstant n u + atConstant n v := by
  ext p
  simp only [atConstant,Pi.add_apply]
  split <;> simp

omit [DecidableEq γ] [Fintype γ] in
lemma lift_constant (k : γ → ℤ) :
    atConstant n (lift k) = lift (atConstant n k) := by
  funext p
  simp [atConstant,lift]

def recent (n : ℕ) (c y : Vec d) := S.polarize (atConstant n (S.coords (c-y)))

omit [DecidableEq γ] in
lemma recent_cont (c : Vec d) : Continuous (S.recent n c) := by
  have hc := S.coords.continuous_of_finiteDimensional.comp
    (continuous_const.sub continuous_id : Continuous (fun z => c-z))
  apply S.polarize_cont.comp
  apply continuous_pi
  intro i
  simp only [atConstant]
  split
  · exact (continuous_apply _).comp hc
  exact continuous_const

omit [DecidableEq γ] [Fintype γ] in
lemma change_center (c y : Vec d) (Z : Space W (Var n)) :
    S.coordsAt c (Z+S.recent n c y) = S.coordsAt y Z := by
  rw [recent,translated]
  funext p
  rw [Pi.add_apply,coordsAt,atConstant,coordsAt]
  split
  · rw [← Pi.add_apply,← map_add,sub_add_sub_cancel]
  rw [add_zero]

omit [DecidableEq γ] [Fintype γ] in
lemma difference_root (Z Y : Space W (Var n))
    (he : ∀ s t, (s ≠ none ∨ t ≠ none) → Z.val s t = Y.val s t) :
    S.coordsAt c Z = S.coordsAt c Y +
      atConstant n (S.coords (ordinary Z (mon none none) - ordinary Y (mon none none))) := by
  funext p
  rw [Pi.add_apply,coordsAt,atConstant,coordsAt]
  split
  next h =>
    rw [h,← Pi.add_apply,← map_add]
    rw [show ordinary Y (mon none none) - c + (ordinary Z (mon none none) -
      ordinary Y (mon none none)) = ordinary Z (mon none none) - c by abel]
  next h =>
    have hd : p.1.val.1 ≠ none ∨ p.1.val.2 ≠ none := by
      by_contra! hn
      exact h (by rw [← mon_restore p.1,hn.1,hn.2])
    have ho : ordinary Z p.1 = ordinary Y p.1 := by
      funext i
      simp only [ordinary,he _ _ hd]
    rw [ho,add_zero]

end RealAxes
end DL
end FourTerm
