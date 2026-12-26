module

public import FourTermBound.DVPartnerEmbedding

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


open DK
variable {R : System d f}

namespace Block
variable (e : Fin f ↪ Fin l)

def matrix (A : Fin f → Pt f) : Fin l → Pt l := pad e (fun i => pad e (A i))

lemma matrix_sum (A : Fin f → Pt f) (x y : Vec l) :
    ∑ i, ∑ j, ((matrix e A i j):ℝ)*x i*y j =
    ∑ i, ∑ j, (A i j:ℝ)*read e x i*read e y j := by
  have hh := pad_sum e (fun i => pad e (A i))
    (fun i (p : Pt l) => ∑ j, (p j:ℝ)*x i*y j) (by simp)
  apply hh.trans
  exact sum_congr rfl fun i _ =>
    pad_sum e (A i) (fun j a => (a:ℝ)*x (e i)*y j) (by simp)

def liftLaw (G : Law f k) : Law l k where
  Ω i := matrix e (G.Ω i)
  alternating x i := (matrix_sum e (G.Ω i) x x).trans (G.alternating (read e x) i)

lemma lift_cross (G : Law f k) (x y : Vec l) :
    (liftLaw e G).cross x y = G.cross (read e x) (read e y) :=
  funext fun i => matrix_sum e (G.Ω i) x y

lemma lift_low (h : LowLaw W L) : LowLaw (liftLaw e W) L := by
  intro x y s t hs ht hx hy
  rw [lift_cross]
  exact h _ _ _ _ hs ht (fun i => hx (e i)) (fun i => hy (e i))

def stackedLaw (U : Fin k → Law l 1) : Law l k where
  Ω i := (U i).Ω 0
  alternating x i := (U i).alternating x 0

lemma stacked_cross (U : Fin k → Law l 1) (x y : Vec l) (i : Fin k) :
    (stackedLaw U).cross x y i = (U i).cross x y 0 := rfl

lemma stacked_low (U : Fin k → Law l 1) (h : ∀ i, LowLaw (U i) L) :
    LowLaw (stackedLaw U) L :=
  fun x y s t hs ht hx hy i => h i x y s t hs ht hx hy 0

end Block

end DH
end FourTerm
