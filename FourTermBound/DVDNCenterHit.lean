module

public import FourTermBound.DVDNCenterCost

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

/-- A consequence of DN (5) that is uniform over the support.
The permitted radius here is v, while DN gives v/10. -/
def Located (Q : Rule (Drawn A)) : Prop :=
  ∀ L ∈ Q.nodes, ∀ z ∈ A.box.sites,
    bounds (value U.C (L.R.site z)) A.b (chartWidth (B p) w)

lemma buffer_fits (call : Call p C δ w t I f U) :
    chartWidth (B p) w + chartWidth (B p) w ≤ buffer p w := by
  have hb := call.forecast.large
  have hv : 4*exp (-(4*B p)) ≤ FourTerm.gap p := by
    apply le_trans _ call.forecast.gapLo
    apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 4] : 4 ≤ exp 4)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hb]
  unfold chartWidth buffer
  linarith only [mul_le_mul_of_nonneg_right hv call.width.le]

lemma pair_region (call : Call p C δ w t I f U) {x y : Pt I.n} {b : Vec d}
    (h : Near U.centered x (inner (FourTerm.gap p) w))
    (hx : bounds (value U.C x) b (chartWidth (B p) w))
    (hy : bounds (value U.C y) b (chartWidth (B p) w)) :
    region p w U y = 1 := by
  apply ite_eq_left
  apply extend_near h
  intro i
  obtain ⟨m,hm⟩ := hx i
  obtain ⟨n,hn⟩ := hy i
  refine ⟨m-n,?_⟩
  rw [Int.cast_sub,show value U.centered x i-value U.centered y i-(m-n:ℝ) =
    (value U.C x i-b i-m)-(value U.C y i-b i-n) by
      simp only [value,Fiber.centered,Quad.minus_eval];ring]
  exact (abs_sub _ _).trans ((add_le_add hm hn).trans (buffer_fits call))

variable {Q : Rule (Drawn A)}

theorem located_mass (call : Call p C δ w t I f U) (hl : Located Q)
    (hm : 0 < Q.apply (mean (core p w U f))) :
    Q.apply (mean (region p w U)) = Q.apply (fun _ => 1) := by
  obtain ⟨L,hL,h⟩ := Q.select le_rfl hm
  obtain ⟨z,hz,hg⟩ := avg.select h (card_pos.mp A.box.card_pos)
  have hi : Near U.centered (L.R.site z) (inner (FourTerm.gap p) w) := by
    by_contra he
    simp [core,he] at hg
  apply Q.congr
  intro J hJ
  apply (avg.congr (s:=A.box.sites) (g:=fun _ => 1) ?_).trans (avg.const (card_pos.mp A.box.card_pos) 1)
  exact fun u hu => pair_region call hi (hl L hL z hz) (hl J hJ u hu)

theorem hit_to_mean (call : Call p C δ w t I f U) (ht : δ ≤ 1/2)
    (hl : Located Q) (hm : Q.apply (fun _ => 1) = 1)
    (hs : (1-δ/4)*t * Q.apply (mean (region p w U)) < Q.apply (mean (core p w U f))) :
    (1-δ/4)*t ≤ Q.apply (mean f) := by
  have he : 0 ≤ Q.apply (mean (region p w U)) :=
    Q.nonneg fun _ _ => avg.nonneg fun _ _ => (region_range _ _ _ _).1
  have ha := (mul_nonneg (mul_nonneg (by linarith only [ht] : 0 ≤ 1-δ/4)
    call.target.le) he).trans_lt hs
  rw [located_mass call hl ha,hm,mul_one] at hs
  apply hs.le.trans
  apply Q.mono
  intro L _
  apply avg.mono
  intro z hz
  simp only [Function.comp_apply,core]
  split
  · exact le_rfl
  exact (call.sparse.bounds _ (L.R.into hz)).1

end DN
end FourTerm
