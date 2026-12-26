module

public import FourTermBound.DVGroup
public import FourTermBound.DVLinearCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
variable {n m : ℕ} {I J : Box} {f g : Pt n → ℝ}

def linearForm (a : Vec n) : Pt n →+ ℝ where
  toFun x := ∑ i, a i * x i
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,sum_add_distrib]

theorem hom_form (L : Pt n →+ ℝ) (x : Pt n) :
    L x = ∑ i, L (axis i) * x i := by
  have h := congrArg L (split_point x)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  simpa only [zsmul_eq_mul,mul_comm] using h

namespace Affine
theorem hom (L : Pt n →+ ℝ) : Affine L :=
  ⟨0,fun i => L (axis i),funext fun x => by rw [form,zero_add]; exact hom_form _ _⟩

theorem const (c : ℝ) : Affine (n:=n) (fun _ => c) :=
  ⟨c,0,by funext; simp [form]⟩

theorem add (h : Affine f) (hg : Affine g) : Affine (fun x => f x + g x) := by
  obtain ⟨b,a,rfl⟩ := h
  obtain ⟨c,r,rfl⟩ := hg
  refine ⟨b+c,a+r,?_⟩
  funext x
  simp only [form,Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem mul_left (h : Affine f) (c : ℝ) : Affine (fun x => c*f x) := by
  obtain ⟨b,a,rfl⟩ := h
  refine ⟨c*b,fun i => c*a i,?_⟩
  funext x
  simp only [form,mul_add,mul_sum,mul_assoc]

theorem neg (h : Affine f) : Affine (fun x => -f x) := by
  simpa using h.mul_left (-1)

theorem sub (h : Affine f) (hg : Affine g) : Affine (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem quadratic (h : Affine f) : Quadratic f := by
  obtain ⟨b,a,rfl⟩ := h
  exact quadratic_form _ _

theorem product (h : Affine f) (hg : Affine g) :
    Quadratic (fun x => f x * g x) := by
  obtain ⟨b,a,rfl⟩ := h
  obtain ⟨c,r,rfl⟩ := hg
  exact forms_product _ _ _ _

theorem linear_exists (h : Affine f) : ∃ L : Pt n →+ ℝ, ∀ x, f x = f 0 + L x := by
  obtain ⟨b,a,rfl⟩ := h
  exact ⟨linearForm a,fun x => by simp [linearForm,form]⟩

def linear (f : Pt n → ℝ) (h : Affine f) := h.linear_exists.choose

lemma eval (h : Affine f) (x : Pt n) : f x = f 0 + linear f h x := h.linear_exists.choose_spec x

theorem pull {f : Pt I.n → ℝ} (h : Affine f) (j : Cut J I) : Affine (f ∘ j.atPt) := by
  have e : f ∘ j.atPt = fun x => f j.base + ((linear f h).comp j.lin) x := by
    funext x
    rw [Function.comp_apply,eval h (j.atPt _),eval h j.base,Cut.atPt,map_add,
      AddMonoidHom.comp_apply,add_assoc]
  rw [e]
  exact (const _).add (hom _)

lemma on_shift {f : Pt I.n → ℝ} (h : Affine f) (j : Cut J I) (x : Pt J.n) :
    f (j.atPt x) - f j.base = linear f h (j.lin x) := by
  rw [eval h (j.atPt _),eval h j.base,Cut.atPt,map_add,← add_assoc,add_sub_cancel_left]

lemma intCoord (b : Pt n →+ Pt m) (i : Fin m) : Affine (fun x => (b x i:ℝ)) := by
  let L : Pt n →+ ℝ := { toFun := fun x => (b x i:ℝ)
                         map_zero' := by simp
                         map_add' := by intros; simp }
  exact hom L

def floorForm (b : ℝ) (a : Vec n) (u : Pt n) : ℤ := ⌊b⌋ + ∑ i, ⌊a i⌋ * u i

lemma floorForm_affine (b : ℝ) (a : Vec n) : Affine (fun u => (floorForm b a u:ℝ)) := by
  refine ⟨⌊b⌋,fun i => ⌊a i⌋,?_⟩
  funext x
  simp [floorForm,form]

lemma residual_size (b : ℝ) (a : Vec n) (u : Pt n) {T : ℝ}
    (h : ∀ i, |(u i:ℝ)| ≤ T) :
    |form b a u - floorForm b a u| ≤ 1 + n*T := by
  simp only [form,floorForm,Int.cast_add,Int.cast_sum,Int.cast_mul]
  rw [add_sub_add_comm,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_of_nonneg (Int.fract_nonneg b)).trans_le (Int.fract_lt_one _).le) ?_
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (g:=fun _ => T) ?_)
  · simp
  · intro i _
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((abs_of_nonneg (Int.fract_nonneg (a i))).trans_le (Int.fract_lt_one _).le)).trans (h i)

lemma reduce (h : Affine f) :
    ∃ b : Pt n → ℤ, Affine (fun u => (b u:ℝ)) ∧
      ∀ (u : Pt n) (T : ℝ), (∀ i, |(u i:ℝ)| ≤ T) → |f u - b u| ≤ 1+n*T := by
  obtain ⟨b,a,rfl⟩ := h
  exact ⟨_,floorForm_affine b a,fun u _ hu => residual_size _ _ _ hu⟩

end Affine
end FourTerm
