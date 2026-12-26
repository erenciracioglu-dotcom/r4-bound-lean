module

public import FourTermBound.DVActualCap
public import FourTermBound.DVPointTable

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U)
  {D : Products p A.a (DS.rest p A.a)} {hj : 0 ≤ 3} {X : Table A.total 0}
  {x : LongTable A 0} {y : ActualTable A 0} {V : Progressions A.total}

variable {Z Z' : Table I.n 0} {r : ℝ}

variable {q : ℕ} {e : Assign A 0 q} {m₀ : Assign A 0 (modulus x)}
  {Φ : Table A.total 0 → A.Coeff → ℝ} {g : Face 0 → Pt I.n → ℂ}

variable {y₀ : ActualTable A 0}

variable {F : ActualTable A 0 → Table I.n 0 → ℝ} {W : Table I.n 0 → ℝ}


lemma pattern_zero (x : LongTable A 0) (y z : ActualTable A 0) :
    pattern x y = pattern x z := by
  have he : modulus x = 1 := by rw [modulus,zero_index,one_pow]
  have : Subsingleton (ZMod (modulus x)) := by rw [he]; infer_instance
  exact Subsingleton.elim _ _

lemma inserted_zero (g : Face 0 → Pt I.n → ℂ) :
    avg (siteCubes I 0) (fun Z => ‖insertion (I:=I) g Z‖) =
      avg I.sites (fun x => ‖g ∅ x‖) := by
  rw [siteCubes,dot_image,avg,sum_image dot_inj.injOn,card_image_of_injective _ dot_inj,
    spatial_set]
  simp only [insertion,prod_zero_face,site,dot_face]
  rfl

theorem inner_zero (hb : B p ≤ b) (hE : b^100 ≤ E p) (hd : DualBounds A b)
    (hv : DI.Slice b A.box V) (hx : x ∈ cubes 0 (longer (A:=A) V))
    (h : passes D hj b x) (hy : y₀ ∈ cubes 0 (actual (A:=A) V))
    (hp : Projection call V b Φ x y₀ F W) (g : Face 0 → Pt I.n → ℂ) :
    ‖inner call V g Φ x‖ ≤ exp (b^23)*avg I.sites (fun z => ‖g ∅ z‖) := by
  have he : inner call V g Φ x = assigned call V g Φ x (pattern x y₀) :=
    cavg.congr fun y _ => (ite_eq_left (pattern_zero x y y₀)).symm
  rw [he,assigned_avg call hv hx hp g,← inserted_zero g,← avg.mul]
  apply (cavg.norm_le_avg _ _).trans
  apply avg.mono
  intro Z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (loaded_bound call hb hE hd hv hx h hy hp hz) (norm_nonneg _)


variable (H : LiftLaw A)

theorem projected_zero (hb : B p ≤ b) (hE : b^100 ≤ E p) (hd : DualBounds A b)
    (hp : H.Projected call b) (hv : DI.Slice b A.box V) (hg : ∀ s x, ‖g s x‖ ≤ 1) :
    ‖H.score call V g‖ ≤ exp (b^23)*avg I.sites (fun z => ‖g ∅ z‖) + 2*tol p := by
  obtain ⟨D,hD⟩ := hp
  have hj : 0 ≤ 3 := by decide
  obtain ⟨Φ,hΦ,hi⟩ := hD 0 hj V hv
  let v := cavg (cubes 0 V) (computed call D hj b g Φ)
  have hh : ‖H.score call V g-v‖ ≤ 2*tol p := by
    rw [H.score_eq]
    apply cavg.dist (present _ _)
    intro X hx
    have he := H.estimate call hj hv hΦ hg X hx
    rwa [flag,ite_eq_right (not_not.mpr (zero_good _ _ _ _)),zero_add] at he
  have hu : ‖v‖ ≤ exp (b^23)*avg I.sites (fun z => ‖g ∅ z‖) := by
    apply over_long call hj (mul_nonneg (exp_pos _).le (avg.nonneg fun _ _ => norm_nonneg _))
    intro x hx h
    obtain ⟨y,hy⟩ := present 0 (actual (A:=A) V)
    obtain ⟨F,W,hp⟩ := hi x hx h y hy
    exact inner_zero call hb hE hd hv hx h hy hp g
  rw [add_comm]
  exact (norm_le_norm_sub_add _ v).trans (add_le_add hh hu)

end LiftLaw
end DN
end FourTerm
