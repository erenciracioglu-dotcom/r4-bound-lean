module

public import FourTermBound.DVFractionProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace Phase
variable {m n d k p q t : ℕ} {G : Law d k} {x y x' y' : Pt d} {z w : Pt k}

variable {H : AddSubgroup (Vec k)} (A : Signal.Insertion G H m)

lemma asReal_add (x y : Pt d) : asReal (x+y) = asReal x + asReal y := by
  ext i
  simp [asReal]

lemma asReal_inj : Function.Injective (asReal : Pt d → Vec d) := by
  intro x y h
  funext j
  exact_mod_cast (show (x j:ℝ) = (y j:ℝ) from congrFun h j)

lemma additive_lift (T : Vec m →ₗ[ℝ] Vec d)
    (h : ∀ y : Pt m, ∃ x : Pt d, T (asReal y) = asReal x) :
    ∃ U : Pt m →+ Pt d, ∀ y, T (asReal y) = asReal (U y) := by
  choose u hu using h
  refine ⟨⟨⟨u,?_⟩,?_⟩,hu⟩
  · apply asReal_inj
    rw [← hu,asReal_zero,map_zero,asReal_zero]
  intro x y
  apply asReal_inj
  rw [← hu,asReal_add,map_add,hu,hu,asReal_add]

lemma lift_fraction (T : Vec m →ₗ[ℝ] Vec d) (U : Pt m →+ Pt d)
    (h : ∀ y, T (asReal y) = asReal (U y)) (p : ℕ) (y : Pt m) :
    T (frac p y) = frac p (U y) := by
  have he (n : ℕ) (z : Pt n) : frac p z = (p:ℝ)⁻¹ • asReal z := by
    ext i
    simp [frac,asReal,div_eq_mul_inv,mul_comm]
  rw [he,he,map_smul,h]

structure IntegralAction where
  X : Pt m →+ Pt d
  Z : Pt m →+ Pt k
  value : ∀ p y, A.J (frac p y) = DQ.pair p (X y) (Z y)

theorem action (h : A.Integral q) : Nonempty (IntegralAction A) := by
  let T := (LinearMap.fst ℝ _ _).comp A.J
  let R := (LinearMap.snd ℝ _ _).comp A.J
  have ht (y : Pt m) : ∃ x, T (asReal y) = asReal x := by
    obtain ⟨x,z,he⟩ := h y
    exact ⟨times q x,congrArg Prod.fst he⟩
  have hr (y : Pt m) : ∃ z, R (asReal y) = asReal z := by
    obtain ⟨x,z,he⟩ := h y
    exact ⟨z,congrArg Prod.snd he⟩
  obtain ⟨X,hX⟩ := additive_lift T ht
  obtain ⟨Z,hZ⟩ := additive_lift R hr
  exact ⟨⟨X,Z,fun p y => Prod.ext (lift_fraction T X hX p y) (lift_fraction R Z hZ p y)⟩⟩

end Phase
end FourTerm
