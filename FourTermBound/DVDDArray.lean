module

public import FourTermBound.DVDDRestriction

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

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

variable {U : Submodule ℝ (Twin m d)} {S : Line m d}

def array (C : Fin n → Vec n) : Bi (Vec n) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, ∑ j, C i j * x i * y j)
    (by intros; simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma array_at (C : Fin n → Vec n) (x y : Vec n) :
    array C x y = ∑ i, ∑ j, C i j*x i*y j := rfl

def skew (G : Law d 1) : Bi (Vec d) := array fun i j => G.Ω 0 i j

lemma skew_at (G : Law d 1) (x y : Vec d) : skew G x y = G.cross x y 0 := rfl

lemma skew_int (G : Law d 1) (p r : Pt d) :
    ∃ k : ℤ, skew G (asReal p) (asReal r) = k := by
  refine ⟨∑ i, ∑ j, G.Ω 0 i j*p i*r j,?_⟩
  simp only [skew,array_at,asReal,Int.cast_sum,Int.cast_mul]

def extend (A : Line m d) : Vec m →ₗ[ℝ] Vec d where
  toFun x := ∑ i, x i • A (axis i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sum]

lemma extend_at (A : Line m d) (x : Pt m) : extend A (asReal x) = A x := by
  conv_rhs => rw [split_point x,map_sum]
  simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,asReal,map_zsmul,Int.cast_smul_eq_zsmul]

def defect (G : Law d 1) (F : Bi (Twin m d)) : Vec d →ₗ[ℝ] Twin m d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y z => F (vertical m y) z - skew G y z.2)
    (by
      intro x y z
      rw [show vertical m (x+y) = vertical m x + vertical m y by simp [vertical]]
      simp only [map_add,LinearMap.add_apply]
      ring)
    (by
      intro a x z
      rw [show vertical m (a • x) = a • vertical m x by simp [vertical]]
      simp only [map_smul,LinearMap.smul_apply,smul_sub])
    (by
      intro y x z
      simp only [map_add,Prod.snd_add]
      ring)
    (by
      intro a y x
      simp only [map_smul,show (a • x).2 = a • x.2 from rfl,smul_sub])

lemma defect_at (G : Law d 1) (F : Bi (Twin m d)) (y : Vec d) (z : Twin m d) :
    defect G F y z = F (vertical m y) z - G.cross y z.2 0 := rfl

end DD
end FourTerm
