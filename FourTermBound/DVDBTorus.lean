module

public import FourTermBound.DVCZKernel
public import FourTermBound.AECover

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ ShiftRoth DC Grid
open scoped ComplexConjugate
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p v t ε : ℝ}
variable {A C U P Z : Finset G} {m n : ℕ}
variable {x y h : G}
variable {φ : Vec m → ℝ} {γ : G → Vec m} {χ : CharG G} {T f g : G → ℝ}

def AffineData (γ : G → Vec m) :=
  ∀ x y z, ByInt (γ (x+y)-γ x) (γ (z+y)-γ z)

def axisChar (hc : AffineData γ) (i : Fin m) : CharG G :=
  ⟨fun x => wave (γ x i-γ 0 i),(freq_char hc i).start,(freq_char hc i).add⟩

def axes (hc : AffineData γ) := univ.image (axisChar hc)

omit [Fintype G] in
lemma axes_size (hc : AffineData γ) : size (axes hc) ≤ m := by
  unfold ShiftRoth.size axes
  exact Nat.cast_le.mpr (by simpa only [card_univ,Fintype.card_fin] using
    (card_image_le (f:=axisChar hc) (s:=univ)))

omit [Fintype G] in
lemma axis_change (hc : AffineData γ) (i : Fin m) (x h : G) :
    wave (γ (x+h) i-γ x i) = axisChar hc i h := by
  obtain ⟨z,hz⟩ := hc x h 0
  have he := congrFun hz i
  simp only [Pi.sub_apply,Pi.add_apply,asReal,zero_add] at he
  rw [he,wave.add,wave.integer,mul_one]
  rfl

lemma periodic_move (hc : AffineData γ) (hh : h ∈ ball (axes hc) r) (x : G) :
    ∃ z : Pt m, Bounded (γ (x+h)-(γ x+asReal z)) r := by
  refine ⟨fun i => nearest (γ (x+h) i-γ x i),fun i => ?_⟩
  have hv := mem_ball.mp hh (axisChar hc i) (mem_image_of_mem _ (mem_univ i))
  have hl := wave.lower (γ (x+h) i-γ x i)
  rw [axis_change hc] at hl
  simp only [Pi.sub_apply,Pi.add_apply,asReal,← sub_sub]
  unfold residual at hl
  linarith only [hl,hv,norm_nonneg (axisChar hc i h-1),abs_nonneg (γ (x+h) i-γ x i-
    (nearest (γ (x+h) i-γ x i):ℝ))]

lemma torus_change (hc : AffineData γ) (hφ : LogControl K φ) (hr : 0 ≤ r)
    (hh : h ∈ ball (axes hc) r) (x : G) :
    |log (φ (γ (x+h)))-log (φ (γ x))| ≤ K*r := by
  obtain ⟨z,hz⟩ := periodic_move hc hh x
  simpa only [hφ.period (γ x) z] using hφ.lip _ _ r hr hz

end DB
end FourTerm
