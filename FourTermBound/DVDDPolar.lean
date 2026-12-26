module

public import FourTermBound.DVDDArray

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

/-- Polar form of the homogeneous phase on the lattice. -/
structure Polar (G : Law d 1) (X : Line m d) (Z : Pt m → ℝ) (P : Bi (Twin m d)) : Prop where
  symm : Symmetric P
  eval : ∀ t v, P (asReal t,v) (asReal t,v)/2 = high Z t - G.cross (X t) v 0
  vert : ∀ y t v, P (vertical m y) (asReal t,v) = G.cross y (X t) 0

def directed (G : Law d 1) (X : Line m d) (Q : Quad m) : Bi (Twin m d) :=
  LinearMap.mk₂ ℝ
    (fun x y => array Q.q x.1 y.1 - skew G (extend X x.1) y.2)
    (by
      intro x y z
      simp only [Prod.fst_add,map_add,LinearMap.add_apply]
      ring)
    (by
      intro a x y
      simp only [show (a • x).1 = a • x.1 from rfl,map_smul,LinearMap.smul_apply,smul_sub])
    (by
      intro z x y
      simp only [Prod.fst_add,Prod.snd_add,map_add]
      ring)
    (by
      intro a y x
      simp only [show (a • x).1 = a • x.1 from rfl,show (a • x).2 = a • x.2 from rfl,
        map_smul,smul_sub])

lemma directed_at (G : Law d 1) (X : Line m d) (Q : Quad m) (x y : Twin m d) :
    directed G X Q x y = array Q.q x.1 y.1 - skew G (extend X x.1) y.2 := rfl

lemma high_at (Q : Quad m) (x : Pt m) :
    high Q.eval x = array Q.q (asReal x) (asReal x) := by
  simp [high,Quad.eval,array_at,asReal,sum_neg_distrib]
  ring

theorem has_polar (G : Law d 1) (X : Line m d) {Z : Pt m → ℝ} (hz : Quadratic Z) :
    ∃ P, Polar G X Z P := by
  obtain ⟨Q,hQ⟩ := hz
  rw [← funext hQ]
  let F := directed G X Q
  refine ⟨F+F.flip,fun x y => ?_,fun t v => ?_,fun y t v => ?_⟩
  · simp only [LinearMap.add_apply,LinearMap.flip_apply]
    exact add_comm _ _
  · simp only [F,LinearMap.add_apply,LinearMap.flip_apply,directed_at,
      extend_at,skew_at,high_at]
    ring
  · simp only [F,LinearMap.add_apply,LinearMap.flip_apply,directed_at,vertical,extend_at,
      map_zero,LinearMap.zero_apply,sub_zero,zero_sub,zero_add,skew_at]
    rw [Signal.cross_reverse G (X t) y,Pi.neg_apply,neg_neg]

end DD
end FourTerm
