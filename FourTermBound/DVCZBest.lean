module

public import FourTermBound.DVCZMixture

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AIScore, AIStart, AIOpt to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D t : ℝ} {W : ℝ → Finset G} {U : Finset G}

structure Fits (A U : Finset G) (W : ℝ → Finset G) (b L g t : ℝ) (h : G → ℝ)
    (P : Finset G) : Prop where
  blend : Mixture A h
  bound : Bound h b g
  gl : 1 ≤ g
  gu : g ≤ L
  tn : 0 ≤ t
  inU : P ⊆ U
  inW : P ⊆ W t
  ne : P.Nonempty
  high : 1 ≤ self h b P

structure Best (A U : Finset G) (W : ℝ → Finset G) (b L D g t : ℝ) (h : G → ℝ)
    (P : Finset G) : Prop extends Fits A U W b L g t h P where
  wide : ∀ g' t' h' P', Fits A U W b L g' t' h' P' →
    score b L D g' t' h' P' ≤ score b L D g t h P + 1
  exactP : ∀ P', Fits A U W b L g t h P' →
    score b L D g t h P' ≤ score b L D g t h P

lemma Fits.level (c : Fits A U W b L g t h P) :
    0 ≤ log (self h b P) ∧ log (self h b P) ≤ g :=
  ⟨log_nonneg c.high,(log_le_iff_le_exp (by linarith only [c.high])).mpr (c.bound.cap c.ne)⟩

lemma Fits.upper (c : Fits A U W b L g t h P) (pl : Plan L D) :
    score b L D g t h P ≤ log (size U) + D*2 := by
  have e := c.level
  have r : phi g (log (self h b P)) ≤ 2 := by
    have w := div_le_one_of_le₀ (show log (self h b P) ≤ 1+log (self h b P) by linarith)
      (by linarith only [e.1])
    unfold phi
    linarith only [w,div_le_one_of_le₀ e.2 (by linarith only [c.gl])]
  unfold score
  linarith only [log_le_log (size_pos.mpr c.ne) (size_mono c.inU),c.tn,
    mul_le_mul_of_nonneg_left r pl.dp.le]

theorem best_exists (pl : Plan L D) {g₀ t₀ : ℝ} {h₀ : G → ℝ} {P₀ : Finset G}
    (seed : Fits A U W b L g₀ t₀ h₀ P₀) :
    ∃ g t h P, Best A U W b L D g t h P := by
  let S : Set ℝ := {w | ∃ g t h P, Fits A U W b L g t h P ∧ score b L D g t h P = w}
  have n : S.Nonempty := ⟨_,g₀,t₀,h₀,P₀,seed,rfl⟩
  have bd : BddAbove S := by
    refine ⟨log (size U) + D*2,?_⟩
    rintro _ ⟨g,t,h,P,c,rfl⟩
    exact c.upper pl
  obtain ⟨w,⟨g,t,h,P,c,rfl⟩,a⟩ := exists_lt_of_lt_csSup n
    (show sSup S-1 < sSup S by linarith)
  let T := U.powerset.filter (Fits A U W b L g t h)
  have ne : T.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr c.inU,c⟩⟩
  obtain ⟨Y,hy,best⟩ := exists_max_image T (score b L D g t h) ne
  have aux : ∀ V, Fits A U W b L g t h V → score b L D g t h V ≤ score b L D g t h Y :=
    fun V k => best V (mem_filter.mpr ⟨mem_powerset.mpr k.inU,k⟩)
  refine ⟨g,t,h,Y,(mem_filter.mp hy).2,?_,aux⟩
  intro g' t' h' V k
  have up := le_csSup bd (show score b L D g' t' h' V ∈ S from ⟨g',t',h',V,k,rfl⟩)
  linarith only [aux P c,up,a]
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

lemma start_best (p : Plan L D)
    (best : Best A U W b L D g t h P)
    {Y : Finset G} {f : G → ℝ}
    (seed : Fits A U W b L L 0 f Y) (sc : Paid (size U) (size Y) (D/1000))
    (se : 103/100 ≤ self f b Y) :
    11/1000 ≤ log (self h b P) ∧ t ≤ 3*D ∧ Paid (size U) (size P) (3*D) := by
  have pu := size_pos.mpr (seed.ne.mono seed.inU)
  have sd := (price_log pu (size_pos.mpr seed.ne)).mp sc
  have su := log_le_log (size_pos.mpr best.ne) (size_mono best.inU)
  have w := best.wide _ _ _ _ seed
  unfold score at w
  have pd := p.dp
  have aux : log (size U) + t + D*(23/1000) ≤ log (size P) + D*phi g (log (self h b P)) := by
    linarith only [sd,w,mul_le_mul_of_nonneg_left (phi_seed p se) pd.le,p.ge,p.room]
  have e := best.toFits.level
  have tn := best.tn
  have small := mul_le_mul_of_nonneg_left (phi_small e.1 best.gl) pd.le
  have bound : phi g (log (self h b P)) ≤ 2 := by
    have m := div_le_one_of_le₀ (show log (self h b P) ≤ 1+log (self h b P) by linarith)
      (by linarith only [e.1])
    unfold phi
    linarith only [m,div_le_one_of_le₀ e.2 (by linarith only [best.gl])]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pd
    linarith only [aux,tn,su,pd,small]
  · linarith only [aux,su,pd,mul_le_mul_of_nonneg_left bound pd.le]
  · rw [price_log pu (size_pos.mpr best.ne)]
    linarith only [aux,tn,pd,mul_le_mul_of_nonneg_left bound pd.le]
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

structure Opt (A U : Finset G) (W : ℝ → Finset G) (b L D g z s t : ℝ)
    (h : G → ℝ) (P : Finset G) : Prop where
  best : Best A U W b L D g t h P
  pars : Point L D g z s
  val : self h b P = exp z

namespace Opt
variable (o : Opt A U W b L D g z s t h P)
include o

lemma price (p : P.Nonempty) {a : ℝ} (sub : Y ⊆ P) (cost : Paid (size P) (size Y) a)
    (ha : 0 ≤ a) (cap : 2*s*a ≤ D*(1+z)) :
    self h b Y ≤ exp z * exp (2*s*a/D) := by
  have m := o.pars
  have d := m.toPlan.dp
  rw [←exp_add]
  by_cases hY : 1 ≤ self h b Y
  · have k := o.best
    have y := size_pos.mp (cost.pos (size_pos.mpr p))
    have f : Fits A U W b L g t h Y :=
      ⟨k.blend,k.bound,k.gl,k.gu,k.tn,sub.trans k.inU,sub.trans k.inW,y,hY⟩
    have e := k.exactP Y f
    unfold score at e
    rw [o.val,log_exp] at e
    have v : phi g (log (self h b Y)) ≤ phi g z + a/D := by
      apply le_of_mul_le_mul_left _ d
      rw [mul_add,mul_div_cancel₀ _ d.ne']
      linarith only [e,(price_log (size_pos.mpr p) (size_pos.mpr y)).mp cost]
    rw [←log_le_iff_le_exp (by linarith only [hY]),mul_div_assoc]
    exact m.above (div_nonneg ha d.le) (by rw [←mul_div_assoc]; exact (div_le_iff₀ d).mpr (by linarith only [cap])) (log_nonneg hY) v
  · apply (le_of_not_ge hY).trans
    exact one_le_exp_iff.mpr (add_nonneg m.zp.le (div_nonneg
      (mul_nonneg (by linarith only [m.sp]) ha) d.le))

lemma no_growth {K v : ℝ} (lo : 100 ≤ K) (hi : 100*s*K ≤ D*(1+z))
    (ve : 10000*v*D = s*K)
    (sub : Y ⊆ U) (w : Y ⊆ W (t+1)) (growth : Paid (size P) (size Y) (-(K/2)))
    (e : exp (z-9*v) ≤ self h b Y) : False := by
  have m := o.pars
  have d := m.toPlan.dp
  have a := m.sp
  have k := o.best
  have vp : 0 < v := by
    have g0 := mul_pos a (show 0 < K by linarith)
    by_contra! h1
    linarith only [ve,g0,mul_nonpos_of_nonpos_of_nonneg h1 d.le]
  have v1 : 10^6*v ≤ 1+z := by
    apply le_of_mul_le_mul_right _ d
    linarith only [ve,hi]
  have pos : 0 ≤ z-9*v := by linarith only [m.zl,v1]
  have yn := size_pos.mp (growth.pos (size_pos.mpr k.ne))
  have f : Fits A U W b L g (t+1) h Y :=
    ⟨k.blend,k.bound,k.gl,k.gu,by linarith only [k.tn],sub,w,yn,(one_le_exp_iff.mpr pos).trans e⟩
  have wide := k.wide _ _ _ _ f
  unfold score at wide
  rw [o.val,log_exp] at wide
  have up := (price_log (size_pos.mpr k.ne) (size_pos.mpr yn)).mp growth
  have low := m.below (by linarith only [vp] : 0 ≤ 9*v)
    (by linarith only [v1,m.zl,vp]) pos
  have t' : phi g (z-9*v) ≤ phi g (log (self h b Y)) := by
    have r := (le_log_iff_exp_le (by linarith only [f.high])).mpr e
    exact phi_le pos r m.gp
  have a1 : D*(2*(9*v)/s) = 18*K/10000 := by
    rw [←mul_div_assoc,div_eq_iff a.ne']
    linarith only [ve]
  linarith only [a1,wide,up,lo,mul_le_mul_of_nonneg_left t' d.le,mul_le_mul_of_nonneg_left low d.le]

end Opt
end

end ShiftRoth.Pair.Optimize.Levels.Strong
