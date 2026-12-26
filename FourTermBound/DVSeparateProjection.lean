module

public import FourTermBound.DVSeparateAxis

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


variable {u v : Line J.n d} {i : Fin J.n} {j : Fin d}


lemma linear_zero (u : Line n d) (j : Fin d) (h : ∀ i, u (axis i) j = 0) (x : Pt n) :
    u x j = 0 := by
  have he := congrArg u (split_point x)
  rw [map_sum] at he
  simp only [map_zsmul] at he
  rw [he,Finset.sum_apply]
  simp only [Pi.smul_apply,h,smul_zero,sum_const_zero]

lemma separate_row (hu : Slow J L u) (hv : RationalAt B v)
    (he : ∀ y, u y j + v y j = 0)
    (hs : ∀ i, exp (B+L) < edge J i) :
    (∀ y, u y j = 0) ∧ (∀ y, v y j = 0) := by
  have hz := linear_zero u j (fun i => separate_axis hu hv (he _) (hs i))
  exact ⟨hz,fun y => by linarith only [hz y,he y]⟩

lemma separate_projection {M : DK.Frame d} {R : ℝ} (hm : M.good R) (hd : (d:ℝ) ≤ R)
    (hu : Slow J L u) (hv : RationalAt B v) (he : ∀ y, M.space.mem (u y + v y))
    (hs : ∀ i, exp (B+(R+(R+L))) < edge J i) :
    (∀ y, M.space.mem (u y)) ∧ (∀ y, M.space.mem (v y)) := by
  let U := (rowsMap M).toAddMonoidHom.comp u
  let V := (rowsMap M).toAddMonoidHom.comp v
  have hx : Slow J (R+(R+L)) U := hu.rows hd hm
  have hr : RationalAt B V := hv.rows M
  have ht (j) (hj : j ∉ M.free) :
      (∀ y, U y j = 0) ∧ (∀ y, V y j = 0) := by
    refine separate_row hx hr (fun y => ?_) hs
    have h := (M.mem _).mp (he y) j hj
    rw [DJ.char_add] at h
    exact h
  exact ⟨fun y => (M.mem _).mpr fun j hj => (ht j hj).1 y,
    fun y => (M.mem _).mpr fun j hj => (ht j hj).2 y⟩

end DH
end FourTerm
