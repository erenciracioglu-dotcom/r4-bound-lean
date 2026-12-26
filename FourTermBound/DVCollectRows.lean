module

public import FourTermBound.DVLowAction
public import FourTermBound.DVSlowAt
public import FourTermBound.DVPureMap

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


def combineRows (F : Fin d → Pt n → Vec d) (x : Pt n) : Vec d := fun i => F i x i

def combineLines (F : Fin d → Line n d) : Line n d where
  toFun x i := F i x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

namespace Collected
variable {g : Fin d → Pt n → Vec d} {u : Fin d → Pt J.n → Vec d}

lemma slow (h : ∀ i, Slow J L (u i)) : Slow J L (combineRows u) :=
  fun y hy i => h i y hy i

lemma pure (h : ∀ i, Pure (g i)) : Pure (combineRows g) := by
  refine ⟨fun j => (h j).quad j,funext fun i => ?_,fun y => funext fun i => ?_⟩
  · exact congrFun (h i).zero i
  exact congrFun ((h i).even y) i

variable (p : Fin d → ℕ) (U₀ : Fin d → Pt n → Pt d)

def lift (x : Pt n) (i : Fin d) : ℤ := (((∏ i, p i)/p i : ℕ):ℤ)*U₀ i x i

lemma lift_at (hp : ∀ i, 0 < p i) (x : Pt n) (i : Fin d) :
    DQ.frac (∏ i, p i) (lift p U₀ x) i = DQ.frac (p i) (U₀ i x) i := by
  have hh : (((∏ i, p i) / p i:ℕ):ℝ)*p i = (∏ i, p i : ℕ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem p (mem_univ i))
  have ht : 0 < ∏ i, p i := prod_pos fun i _ => hp i
  have hi := hp i
  rw [frac,frac,lift,Int.cast_mul,Int.cast_natCast,div_eq_div_iff (by positivity) (by positivity)]
  rw [← hh]
  ring

lemma rational (h : ∀ i, RationalAt L (g i)) :
    RationalAt (d*L) (combineRows g) := by
  choose p hp hq hr using h
  unfold Fractions at hr
  choose Z hZ hm using hr
  refine ⟨∏ i, p i,prod_pos fun i _ => hp i,?_,lift p Z,fun y => funext fun i => ?_,
    fun l x y e i => ?_⟩
  · rw [Nat.cast_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin,exp_nat_mul] using
      prod_le_prod₀ (s:=univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (p i)) (fun i _ => hq i)
  · rw [lift_at p Z hp]
    exact congrFun (hZ i y) i
  rw [lift,lift,← mul_sub]
  exact dvd_mul_of_dvd_right (hm i l x y e i) _

end Collected

end DH
end FourTerm
