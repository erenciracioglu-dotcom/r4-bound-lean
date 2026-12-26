module

public import FourTermBound.DVCZChoice

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Specialization of AIMeet, AIEarn to the optimizer preserving all square bounds.

section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c : ℝ} {W : ℝ → Finset G} {U Q X S M : Finset G}

theorem close (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T)
    {x : G} (sub : Y ⊆ translate P x) (n : Y.Nonempty)
    (price : Paid (size P) (size Y) (4*T)) :
    exp z*(1-2*err D s T) ≤ energy (kernel h b) Y (translate P x) ∧
      self h b Y ≤ exp z*(1+16*err D s T) := by
  have a : (translate Y (-x)).Nonempty := size_pos.mp (by rw [size_translate]; exact size_pos.mpr n)
  have b1 := o.every a (move_back sub)
  have e : energy (kernel h b) (translate Y (-x)) P = energy (kernel h b) Y (translate P x) := by
    unfold energy
    rw [avg_move]
    apply avg_congr
    intro u _
    rw [avg_move]
    apply avg_congr
    intro i _
    rw [show -x+u-i=u-(x+i) by abel]
  rw [e] at b1
  constructor
  · rw [show 2*s/D=2*(s/D) by ring] at b1
    exact (mul_le_mul_of_nonneg_left (by linarith only [p.te]) (exp_pos z).le).trans b1
  have c := o.price o.best.ne (move_back sub) (a:=4*T) (by rw [size_translate]; exact price)
    (by linarith only [p.tp]) (by linarith only [p.small,p.toPlan.dp,mul_pos p.toPlan.dp p.toPoint.zp])
  unfold self at c ⊢
  rw [energy_move,show 2*s*(4*T)/D=8*err D s T by unfold err; ring] at c
  exact c.trans (mul_le_mul_of_nonneg_left
    ((exp_small (by linarith only [p.ep]) (by linarith only [p.maxErr])).trans_eq (by ring)) (exp_pos z).le)

theorem meet (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) {F : G → Finset G}
    (pack : Pack P Y X F T (T/10^9)) :
    ∃ a ∈ X, ∃ Z ⊆ X, Z.Nonempty ∧ Paid (size X) (size Z) (4*T) ∧
      ∀ x ∈ Z, exp z*(1-40*err D s T) ≤
        energy (kernel h b) (translate P x) (translate P a) := by
  let S := fun x => translate (F x) x
  have cov : ∀ x ∈ X, S x ⊆ Y := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [add_comm]
    exact pack.cover x hx z hz
  have sub : ∀ x ∈ X, S x ⊆ translate P x :=
    fun x hx => image_mono _ (pack.inside x hx)
  have pn := size_pos.mpr o.best.ne
  obtain ⟨a,ha,Z,zx,zn,cost,row⟩ := overlaps pack.ne S cov (p:=size P) (K:=T)
    (fun x hx => by unfold S; rw [size_translate]; exact
      (pack.count x hx).relax (size_nonneg _) (by linarith only [p.tp]))
    (fun x hx => by unfold S; rw [size_translate]; exact size_mono (pack.inside x hx))
    (by linarith only [p.tall,p.toPlan.large]) pn pack.bound
  refine ⟨a,ha,Z,zx,zn,cost,?_⟩
  intro x hx
  have i := size_pos.mp ((row x hx).pos pn)
  have j := close o p (inter_subset_left.trans (sub x (zx hx))) i (row x hx)
  have l := close o p (inter_subset_right.trans (sub a ha)) i (row x hx)
  have m := cross h o.best.bound.bp.le (translate P x) (translate P a) (S x ∩ S a)
  have e (r : G) : self h b (translate P r) = exp z :=
    (energy_move _ _ _).trans o.val
  rw [e,e] at m
  linarith only [m,j.1,j.2,l.1]
end


section
variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}
variable {L D z s t R J T K v B C c r j : ℝ}
variable {W : ℝ → Finset G} {U Q X S M V : Finset G}

theorem earn (o : Opt A U W b L D g z s t h P)
    (p : Plane L D g z s R J T) {n : ℕ} (nr : R = idx (n+1))
    (a : Choice h P b z (idx n) j) (vn : V.Nonempty)
    (en : exp z*(1-162*err D s T) ≤ self (smooth h V) b P) :
    ∃ x, 1001/1000*exp (max 1 (j/2)/100) ≤ b*smooth (mass A) V x := by
  have bp := o.best.bound.bp
  have m := p.err_frac
  rw [nr,idx_step] at m
  have e : 162 * err D s T ≤ 1/(10^20*idx n) := by
    apply (le_div_iff₀ (by have := idx_p n; positivity)).mpr
    linarith only [m]
  have ev : Eligible h P b z (idx n) V :=
    ⟨vn,(mul_le_mul_of_nonneg_left (sub_le_sub_left e 1) (exp_pos _).le).trans en⟩
  by_contra! no
  have up : ∀ x, b*smooth h V x ≤ exp (9999/10^7+max 1 (j/2)/100) := by
    intro x
    obtain ⟨y,hy⟩ := o.best.blend.max V x
    rw [exp_add]
    exact ((mul_le_mul_of_nonneg_left hy bp.le).trans (no y).le).trans
      (mul_le_mul_of_nonneg_right small_factor (exp_pos _).le)
  by_cases le : 1 ≤ j/2
  · rw [max_eq_right le] at up
    obtain ⟨x,hx⟩ := a.least V ev
    rcases le_max_iff.mp hx with u|u
    · linarith only [exp_le_exp.mp u,le]
    · linarith only [exp_le_exp.mp (u.trans (up x)),le]
  rw [max_eq_left (le_of_not_ge le)] at up
  have u := o.best.blend.renew vn
  have bound : Bound (smooth h V) b (9999/10^7+1/100) := ⟨bp,u.nn,u.one,up⟩
  have w := exp_le_exp.mp ((p.shrink.trans en).trans (bound.cap o.best.ne))
  norm_num at w
end

end ShiftRoth.Pair.Optimize.Levels.Strong
