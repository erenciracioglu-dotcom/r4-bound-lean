module

public import FourTermBound.DVCZBest

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AIChoose, AIDelete, AIStable, AICap to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t r j : ℝ} {W : ℝ → Finset G} {U Q X V : Finset G}

lemma exists_choice (o : Opt A U W b L D g z s t h P) (pr : 1 ≤ r) :
    ∃ j, Choice h P b z r j ∧ j ≤ L := by
  let f := fun (V : Finset G) x => max (exp 1) (b*smooth h V x)
  have rr : ∀ V, ∃ x, x ∈ (univ : Finset G) ∧ ∀ y ∈ (univ : Finset G), f V y ≤ f V x :=
    fun V => exists_max_image _ (f V) univ_nonempty
  choose x _ k using rr
  let T := univ.filter (Eligible h P b z r)
  have rv : 0 < r := by linarith
  have zero : Eligible h P b z r {0} := by
    refine ⟨singleton_nonempty _,?_⟩
    rw [identity_avg,o.val]
    exact mul_le_of_le_one_right (exp_pos _).le (by have : 0 ≤ 1/((10:ℝ)^20*r) := by positivity
                                                    linarith)
  have t0 : {0} ∈ T := mem_filter.mpr ⟨mem_univ _,zero⟩
  obtain ⟨V,hV,m⟩ := exists_min_image T (fun V => f V (x V)) ⟨_,t0⟩
  have ev := (mem_filter.mp hV).2
  have one : exp 1 ≤ f V (x V) := le_max_left _ _
  have a : 0 < f V (x V) := (exp_pos _).trans_le one
  have u := o.best.blend.renew ev.1
  refine ⟨log (f V (x V)),⟨(le_log_iff_exp_le a).mpr one,
    ⟨V,ev,o.best.bound.bp,u.nn,u.one,?_⟩,?_⟩,?_⟩
  · intro y
    rw [exp_log a]
    exact (le_max_right (exp 1) _).trans (k V y (mem_univ y))
  · intro V' hv
    refine ⟨x V',?_⟩
    rw [exp_log a]
    exact m V' (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · rw [log_le_iff_le_exp a]
    apply (m _ t0).trans
    unfold f
    rw [identity_avg]
    exact max_le (exp_le_exp.mpr (by linarith only [o.best.gl,o.best.gu]))
      ((o.best.bound.top _).trans (exp_le_exp.mpr o.best.gu))
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t : ℝ} {W : ℝ → Finset G} {U : Finset G}

namespace Opt
variable (o : Opt A U W b L D g z s t h P)
include o

lemma pointwise {y : G} (hy : y ∈ P) :
    exp z*(1-2*s/D) ≤ avg P (fun x => kernel h b (y-x)) := by
  have m := o.pars
  have p := m.toPlan
  have d := p.dp
  have sp := m.sp
  have ps := exp_pos z
  have n := o.best.ne
  let V := P.erase y
  let f := fun i => avg P (fun x => kernel h b (i-x))
  have sizev : size V + 1 = size P := by
    unfold V size
    exact_mod_cast card_erase_add_one hy
  have e : (∑ i ∈ V, f i) + f y = size P*exp z := by
    rw [←o.val]
    unfold self energy
    rw [size_avg n]
    exact sum_erase_add _ f hy
  change _ ≤ f y
  by_cases hv : V.Nonempty
  · have pv := size_pos.mpr hv
    have hi : 1 ≤ size V := by unfold size; exact_mod_cast card_pos.mpr hv
    have c : Paid (size P) (size V) (1/size V) := by
      apply Paid.by_factor pv.le (b:=1/size V+1) _ le_rfl
      rw [add_mul,div_mul_cancel₀ _ pv.ne']
      linarith
    have r : 1/size V ≤ 1 := div_le_one_of_le₀ hi pv.le
    have pay := o.price n (erase_subset y P) c (by positivity)
      (by linarith only [mul_le_mul_of_nonneg_left r sp.le,p.room,m.sl,p.lp,mul_pos d m.zp])
    change self h b V ≤ _ at pay
    have small : 2*s*(1/size V)/D ≤ 1/2 := by
      apply (div_le_iff₀ d).mpr
      linarith only [mul_le_mul_of_nonneg_left r sp.le,p.room,m.sl,p.lp]
    have eq := mul_le_mul_of_nonneg_left (pay.trans
      (mul_le_mul_of_nonneg_left (exp_small (by positivity) small) ps.le)) pv.le
    have aux : size V * (exp z * (1 + 2 * (2*s*(1/size V)/D))) =
        size V * exp z + 4*exp z*(s/D) := by field_simp; ring
    rw [aux] at eq
    have dot := tangent h o.best.bound.bp.le V P 1
    rw [o.val] at dot
    have w := mul_le_mul_of_nonneg_left dot pv.le
    have a : size V * energy (kernel h b) V P = ∑ i ∈ V, f i := size_avg hv f
    rw [show 2*s/D=2*(s/D) by ring]
    linarith only [w,eq,e,a,congrArg (· * exp z) sizev]
  · rw [not_nonempty_iff_eq_empty.mp hv] at e sizev
    simp [size] at sizev
    rw [sum_empty,zero_add] at e
    rw [e]
    apply mul_le_mul_of_nonneg_left _ ps.le |>.trans_eq
    · rw [mul_comm]
    · unfold size
      rw [sizev]
      norm_num
      positivity

lemma every (hy : Y.Nonempty) (sub : Y ⊆ P) :
    exp z*(1-2*s/D) ≤ energy (kernel h b) Y P :=
  avg_lower hy fun _ hi => o.pointwise (sub hi)

lemma every_self (hy : Y.Nonempty) (sub : Y ⊆ P) :
    exp z*(1-4*s/D) ≤ self h b Y := by
  have e := tangent h o.best.bound.bp.le Y P 1
  rw [o.val] at e
  have a := o.every hy sub
  rw [show 4*s/D=2*(2*s/D) by ring]
  linarith only [e,a]

end Opt
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem stable (o : Opt A U W b L D g z s t h P)
    (p : Level L D g z s R J T K v B r j) (w : Eligible h P b z r V)
    (ne : Y.Nonempty) (sub : Y ⊆ P) (pay : Paid (size P) (size Y) (T/10^9)) :
    exp (z-v/2) ≤ self (smooth h V) b Y := by
  let e := 1/(10^20*r)
  obtain ⟨e1,e2,e3,e4⟩ := p.loss_bounds
  have sp := p.sp
  have dp := p.toPlan.dp
  have tp := p.tp
  have rp : 0 < r := by linarith only [p.one]
  have ep : 0 < e := by unfold e; positivity
  have cost := o.price o.best.ne sub pay (by positivity)
    (by linarith only [p.toPlane.small,mul_pos dp p.toPoint.zp,dp])
  have cap : self h b Y ≤ exp z * (1+2*e) := by
    apply cost.trans
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr e2).trans
      (exp_small ep.le (by linarith only [e3]))) (exp_pos _).le
  have low : exp z * (1-e) ≤ energy (kernel h b) Y P := by
    apply le_trans _ (o.every ne sub)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold e
    linarith only [e1,div_pos sp dp,show 2*s/D=2*(s/D) by ring,show 4*s/D=4*(s/D) by ring]
  have u := variance h o.best.bound.bp.le w.1 P Y
  rw [o.val] at u
  have w' : exp z * (1-e) ≤ self (smooth h V) b P := w.2
  have a : exp z * (1-10*e) ≤ self (smooth h V) b Y := by
    linarith only [cap,low,u,w',mul_pos (exp_pos z) ep]
  apply le_trans _ a
  rw [exp_sub,div_le_iff₀ (exp_pos _),mul_assoc]
  apply le_mul_of_one_le_right (exp_pos _).le
  exact cancel_error (half_pos p.vp)
    (by unfold e; linarith only [e4,p.vp]) (by unfold e; linarith only [e3])
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t r j : ℝ} {W : ℝ → Finset G} {U Q X V : Finset G}

lemma choice_cap (o : Opt A U W b L D g z s t h P) (pr : 1 ≤ r)
    (a : Choice h P b z r j) (jl : j ≤ L) : s ≤ 10*j := by
  obtain ⟨V,⟨vn,hv⟩,cap⟩ := a.witness
  have u := o.pars
  have gp := u.gp
  have sp := u.sp
  have dp := u.toPlan.dp
  let y := z-1/10^6
  have yp : 1/1000 ≤ y := by unfold y; linarith only [u.zl]
  have yn : 0 < y := by linarith
  have l : exp y ≤ self (smooth h V) b P := (keep_log pr z).trans hv
  have c : Fits A U W b L j t (smooth h V) P :=
    ⟨o.best.blend.renew vn,cap,a.jl,jl,o.best.tn,o.best.inU,o.best.inW,o.best.ne,
       (one_le_exp_iff.mpr yn.le).trans l⟩
  have h1 := o.best.wide _ _ _ _ c
  unfold score at h1
  rw [o.val,log_exp] at h1
  have jp : 0 < j := by linarith only [a.jl]
  have v := phi_le yn.le ((le_log_iff_exp_le ((exp_pos _).trans_le l)).mpr l) jp
  have step : D*(phi j y - phi g z) ≤ 1 := by
    linarith only [h1,mul_le_mul_of_nonneg_left v dp.le]
  have w : phi g z - phi g y ≤ 2*(1/10^6)/s :=
    u.below (by norm_num) (by linarith only [u.zl]) yn.le
  have p : s*(phi g z - phi g y) ≤ 2*(1/10^6) := by
    linarith only [(le_div_iff₀ sp).mp w]
  have n : s*(phi j y - phi g z) ≤ 1/10^6 := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [mul_le_mul_of_nonneg_left step sp.le,u.toPlan.room,u.sl,u.toPlan.lp]
  have b1 : s*(y/g) ≤ y := by
    rw [←mul_div_assoc,div_le_iff₀ gp]
    linarith only [mul_le_mul_of_nonneg_right u.sg yn.le]
  have b2 : s*(y/j) ≤ 10*y := by
    unfold phi at n p
    linarith only [p,n,b1,yp]
  rw [←mul_div_assoc,div_le_iff₀ jp] at b2
  exact le_of_mul_le_mul_right (by linarith only [b2]) yn
end

end ShiftRoth.Pair.Optimize.Levels.Strong
