module

public import FourTermBound.DVDDCofactor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

open Matrix
namespace Volume
variable {W : Fin (J.n+d) → Twin J.n d} {v : Twin J.n d} {i j : Fin (J.n+d)}
  {ω : Vec (J.n+d)} {s : ℝ}

lemma axis_real (i : Fin n) : asReal (axis i) = Pi.single i 1 := by
  ext j
  simp [asReal,axis,Pi.single_apply]

lemma zero_axis (T : Vec n →ₗ[ℝ] Vec m) (i : Fin m)
    (h : ∀ j, T (asReal (axis j)) i = 0) (v : Vec n) : T v i = 0 := by
  simp only [axis_real] at h
  rw [Phase.apply_linear T]
  exact sum_eq_zero fun _ _ => by rw [h,mul_zero]

lemma lift_axis (X : Line J.n d) (k : Fin J.n) :
    Tube J X (asReal (axis k),X (axis k)) (J.H k:ℝ)⁻¹ := by
  have hk : 0 < (J.H k:ℝ) := by exact_mod_cast J.pos k
  constructor
  · intro i
    by_cases he : i = k
    · subst i
      simp [asReal,axis,inv_mul_cancel₀ hk.ne']
    simp only [axis_real,Pi.single_apply,ite_eq_right he,abs_zero]
    positivity
  intro i
  simp only [extend_at,sub_self,Pi.zero_apply,abs_zero]
  positivity

lemma small_int_zero {x : ℝ} (hi : ∃ a : ℤ, x = a) (hx : |x| < 1) : x = 0 := by
  obtain ⟨a,rfl⟩ := hi
  by_cases he : a = 0
  · rw [he,Int.cast_zero]
  exact False.elim (hx.not_ge (by exact_mod_cast Int.one_le_abs he))

/-- An unretained row can be replaced by a vertical unit.
Otherwise its cofactor is integral and too small on every time unit. -/
theorem pivot (h : ∀ j, Tube J X (W j) (ω j)) (hp : 0 < ω i) (hw : Whole W)
    (hv : vol W ≠ 0) (hs : ∀ j, charge J d ω < ω i * J.H j) :
    ∃ k : Fin d, vol (Function.update W i (vertical J.n (asReal (axis k)))) ≠ 0 := by
  by_contra! hh
  have hz (y : Vec d) : co W (0,y) i = 0 := by
    apply zero_axis ((co W).comp (LinearMap.inr ℝ (Vec J.n) (Vec d))) i _ y
    intro k
    change co W (vertical J.n (asReal (axis k))) i = 0
    rw [co_at,hh]
  have he (x : Vec J.n) (y : Vec d) : co W (x,y) i = co W (x,0) i := by
    rw [show (x,y) = (x,(0:Vec d))+((0:Vec J.n),y) by simp,
      map_add,Pi.add_apply,hz,add_zero]
  have ht (x : Vec J.n) : co W (x,0) i = 0 := by
    apply zero_axis ((co W).comp (LinearMap.inl ℝ (Vec J.n) (Vec d))) i _ x
    intro k
    change co W (asReal (axis k),0) i = 0
    apply small_int_zero
    · simpa only [lattice,asReal_zero] using hw.cofactor (axis k) 0 i
    rw [← he _ (X (axis k))]
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one]
    apply (co_bound h hp (lift_axis X k)).trans_lt
    rw [← div_eq_mul_inv,div_lt_iff₀ (by exact_mod_cast J.pos k : 0 < (J.H k:ℝ))]
    exact hs k
  exact hv ((co_self W i).symm.trans ((he (W i).1 (W i).2).trans (ht _)))

end Volume

end DD
end FourTerm
