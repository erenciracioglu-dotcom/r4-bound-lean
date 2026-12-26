module

public import FourTermBound.DVCXHull

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}


/-- Control on the subspace consisting only of primary output coefficients. -/
def BaseBound (H : Pencil a b m) (k : ℕ) (C : ℝ) :=
  ∀ (x : Vec a) (r : ℝ), 0 ≤ r → Low (H (x,0)) k r → ∀ j, |x j| ≤ C*r

lemma BaseBound.gauge_bound (hc : 0 < C) (h : BaseBound H ((a+b+1)*k) C)
    (x : Coefs a b) (hx : x.2 = 0) (j : Fin a) : x.1 j ≤ C*gauge (hull H k) x := by
  by_contra! he
  have hh := (lt_div_iff₀' hc).mpr he
  obtain ⟨t,ht,ht',hy⟩ := exists_lt_of_gauge_lt (hull_absorb H k) hh
  obtain ⟨v,hv,hxv⟩ := Set.mem_smul_set.mp hy
  have h₁ : Low (H (x.1,0)) ((a+b+1)*k) t := by
    have hz : (x.1,(0 : Vec b)) = x := Prod.ext rfl hx.symm
    rw [hz,← hxv,map_smul]
    simpa only [abs_of_pos ht,mul_one] using (hull_low hv).scale t
  exact ((lt_div_iff₀' hc).mp ht').not_ge ((le_abs_self _).trans (h _ t ht.le h₁ j))

lemma extend_one (hc : 0 < C) (h : BaseBound H ((a+b+1)*k) C) (j : Fin a) :
    ∃ T : Coefs a b →ₗ[ℝ] ℝ, (∀ x : Vec a, T (x,0) = x j) ∧
      ∀ (x : Coefs a b) (r : ℝ), 0 ≤ r → Low (H x) k r → |T x| ≤ C*r := by
  let f : Coefs a b →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (LinearMap.fst ℝ (Vec a) (Vec b))
  let D := LinearMap.ker (LinearMap.snd ℝ (Vec a) (Vec b))
  let N := fun x => C * gauge (hull H k) x
  have hn (t : ℝ) (ht : 0 < t) (x : Coefs a b) : N (t • x) = t*N x := by
    rw [show N (t • x) = C * gauge (hull H k) (t • x) from rfl,gauge_smul_of_nonneg ht.le]
    exact mul_left_comm _ _ _
  have ha (x y : Coefs a b) : N (x+y) ≤ N x + N y := by
    unfold N
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (gauge_add_le (convex_convexHull ℝ _) (hull_absorb H k) x y) hc.le
  obtain ⟨T,hT,hb⟩ := exists_extension_of_le_sublinear (f.toPMap D) N hn ha
    (fun x => h.gauge_bound hc x.val x.property j)
  refine ⟨T,fun x => hT ⟨(x,0),rfl⟩,?_⟩
  have hu (x : Coefs a b) (r : ℝ) (hr : 0 ≤ r) (hl : Low (H x) k r) : T x ≤ C*r :=
    (hb x).trans (mul_le_mul_of_nonneg_left (gauge_small hr hl) hc.le)
  intro x r hr hl
  apply abs_le.mpr
  refine ⟨?_,hu _ _ hr hl⟩
  have hm : Low (H (-x)) k r := by
    rw [map_neg]
    simpa using hl.scale (-1)
  simpa only [map_neg,neg_le] using hu _ _ hr hm

end CX
end FourTerm
