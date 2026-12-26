module

public import FourTermBound.DVDBBlend
public import FourTermBound.DVDBAxesFee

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

lemma regularized (ha : 10^6 ≤ a) (hp : 1 ≤ p) (he : 1 ≤ a*ε)
    (ht : Torus p T) :
    ∃ Z : Finset G, Z.Nonempty ∧ size (univ : Finset G) ≤ exp (100*a*p)*size Z ∧
    ∀ x, exp (-(ε/100))*T x ≤ repeatAvg Z T (passes a p) x ∧
      repeatAvg Z T (passes a p) x ≤ exp (ε/100)*T x := by
  obtain ⟨m,K,φ,γ,hd,hφ,hc,rfl⟩ := ht
  let w : ℝ := 2+p+m+K
  have h₀ := hφ.nonneg
  have hw : 2 ≤ w := by unfold w; linarith only [hp,h₀,Nat.cast_nonneg (α:=ℝ) m]
  have hx := (width_range ha hw).1
  let Z := ball (axes (γ:=γ) hc) (width a w)
  have hz : Z.Nonempty := ball_ne _ hx.le
  refine ⟨Z,hz,axes_fee hc ha hp hw hd,fun x => ?_⟩
  have hl := width_loss ha hp hw h₀
    (by unfold w; linarith only [hp,Nat.cast_nonneg (α:=ℝ) m])
    (by unfold w; linarith only [h₀,Nat.cast_nonneg (α:=ℝ) m]) he
  have hh : ∀ x : G, ∀ y ∈ Z, |log (φ (γ (x-y))) - log (φ (γ x))| ≤ K*width a w := by
    intro x y hy
    have ht := torus_change hc hφ hx.le hy (x-y)
    rw [sub_add_cancel,abs_sub_comm] at ht
    exact ht
  have he' := repeat_loss hz (f:=fun x => φ (γ x)) (fun _ => hφ.pos _) hh (passes a p) x
  exact ⟨(mul_le_mul_of_nonneg_right (exp_monotone (neg_le_neg hl))
    (hφ.pos _).le).trans he'.1,he'.2.trans (mul_le_mul_of_nonneg_right (exp_monotone hl)
      (hφ.pos _).le)⟩
end DB
end FourTerm
