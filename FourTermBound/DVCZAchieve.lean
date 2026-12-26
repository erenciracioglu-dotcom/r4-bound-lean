module

public import FourTermBound.DVCZRun
public import FourTermBound.DVCZEarn

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AIResult, AIResult, AIFound to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

def Found (A Q : Finset G) (b L : ℝ) :=
  ∃ g e, 1 ≤ g ∧ g ≤ L ∧ 0 < e ∧ 1 ≤ 10^13*L*e ∧
    ∃ Z ⊆ Q, Z.Nonempty ∧ Paid (size Q) (size Z) (maxCost L g) ∧
      ∀ V : Finset G, V.Nonempty → Accurate Z V e →
        1+1/100 ≤ b*∑ x, smooth (mass A) V x ^ 2 ∧
        ∃ x, 1001/1000*exp (max 1 (g/2)/100) ≤ b*smooth (mass A) V x
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem sample (o : Opt A U W b L D g z s t h P) (room : Room P U Q W t)
    (zero : (0:G) ∈ Q) (cost : Paid (size U) (size P) (3*D)) : Found A Q b L := by
  have c := fun i => exists_choice o (idx_one i)
  choose f a jl using c
  obtain ⟨n,power,rate⟩ :=
    stopping f (fun i => (a i).jl) jl (choice_cap o (idx_one 0) (a 0) (jl 0))
  have u := (a n).jl
  obtain ⟨T,p⟩ := plane o.pars (idx_one (n+1))
    (by linarith only [u] : 0 < 10^64*f n) (by linarith only [jl n]) power
  obtain ⟨X,sub,pay,Y,F,pack⟩ := run_levels o p room rfl f a jl rate zero cost
  obtain ⟨x,_,Z,zx,zn,e,per⟩ := meet o p pack
  have sig := signal h o.best.bound.bp.le zn o.val per
  refine ⟨f n,_,u,jl n,p.ep,p.minErr,Z,zx.trans sub,zn,
    (pay.trans e).relax (size_nonneg _) (total p u),?_⟩
  intro V vn acc
  have high := retain zn o.best.bound.bp.le p.ep.le acc o.val sig
  refine ⟨?_,earn o p rfl (a n) vn high⟩
  exact le_trans (by linarith only [add_one_le_exp (11/1000-1/10^9)])
    (p.shrink.trans (high.trans (o.best.blend.transfer o.best.ne o.best.bound.bp.le V)))
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}

theorem achieve (pl : Plan L D)
    (geo : Path U Q W (L^3))
    (ha : A.Nonempty) (hb : 0 < b) (hβ : exp (-L) ≤ size A/b)
    (pn : P.Nonempty) (sub : P ⊆ W 0)
    (price : Paid (size U) (size P) (D/1000))
    (high : 103/100 ≤ energy (corr A b) P P) : Found A Q b L := by
  have ly := pl.large
  have lp := pl.lp
  have room0 : 0 ≤ 10*(L^3)^2 := by positivity
  have cap : Bound (mass A) b L := by
    refine ⟨hb,mass_nn A,mass_one ha,fun x => ?_⟩
    have i := (le_div_iff₀ hb).mp hβ
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at i
    exact (mul_le_mul_of_nonneg_left (mass_le A x) hb.le).trans (by
      rw [←mul_div_assoc,mul_one]; exact (div_le_iff₀ (size_pos.mpr ha)).mpr i)
  have ht : 103/100 ≤ self (mass A) b P := high
  have seed : Fits A U W b L L 0 (mass A) P :=
    ⟨Mixture.start ha,cap,by linarith,le_rfl,le_rfl,sub.trans (geo.encl _ room0),sub,pn,
      by linarith only [ht]⟩
  obtain ⟨g,t,h,Y,u⟩ := best_exists pl seed
  obtain ⟨low,th,pay⟩ := start_best pl u seed price ht
  let z := log (self h b Y)
  have zp : 0 < 1+z := by unfold z; linarith only [low]
  let s := 1 / (1/(1+z)^2+1/g)
  have e : 0 < 1/(1+z)^2+1/g := add_pos (one_div_pos.mpr (sq_pos_of_pos zp)) (one_div_pos.mpr (by linarith only [u.gl]))
  have p : Point L D g z s := ⟨pl,u.gl,u.gu,low,u.toFits.level.2,
    one_div_pos.mpr e,one_div_mul_cancel e.ne'⟩
  have o : Opt A U W b L D g z s t h Y :=
    ⟨u,p,(exp_log (by linarith only [u.high] : 0 < self h b Y)).symm⟩
  have tmax : t+1 ≤ 10*(L^3)^2 := by
    rw [pl.budget] at th
    have x := ly.trans (le_self_pow₀ (by linarith only [ly] : 1 ≤ L) (by decide : 4 ≠ 0))
    linarith only [th,mul_le_mul_of_nonneg_right x (sq_nonneg L),one_le_pow₀ (n:=2)
      (show 1 ≤ L by linarith only [ly])]
  have room : ∀ y ∈ Y, ∀ x ∈ Q, ∀ a ∈ Q, y+(x-a) ∈ U ∧ y+(x-a) ∈ W (t+1) := by
    intro y hy x hx a ha'
    have j := geo.step _ 1 le_rfl x hx a ha' y (u.inW hy)
    exact ⟨geo.encl _ tmax j,j⟩
  exact sample o room geo.q0 pay
end

end ShiftRoth.Pair.Optimize.Levels.Strong
