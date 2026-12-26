module

public import FourTermBound.DVMinorOnto
public import FourTermBound.DVIntAffine
public import FourTermBound.DVModEmpty

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k : ℕ} {D : System j s n a d k}

def onFiber (M : ℕ) (b : Pt a) (F : Pt d → Pt k → ℝ)
    (p : Pt a) (x : Pt d) (z : Pt k) :=
  if Matches M p b then F x z else 0

def Invariant (M : ℕ) (φ : Pt a → Pt d → Pt k → ℝ) :=
  ∀ p p' x x' z z', Matches M p p' → Matches M x x' → Matches M z z' →
    φ p x z = φ p' x' z'

lemma onFiber_inv {M : ℕ} (b : Pt a) {F : Pt d → Pt k → ℝ} (h : TestMod M F) :
    Invariant M (onFiber M b F) := by
  intro p p' x x' z z' hp hx hz
  rw [onFiber,onFiber,hp.iff (Matches.same _ _),h.2 x x' z z' hx hz]

namespace Inverse
variable (W : Inverse D)

def out (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) := D.output (W.param i u v t) u v
def first (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) := D.horiz (W.param i u v t) u v
def last (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) := D.central (W.param i u v t) u v

theorem solve_site (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n)
    {F : Pt d → Pt k → ℝ} (hf : TestMod D.M F) :
    D.conditional i b u v F =
      if Matches D.h i (D.site D.base u v) then
        (D.h:ℝ)^j * ((D.M:ℝ)^a * avg (cube D.m D.M) (fun t =>
          onFiber D.M b F (W.out i u v t) (W.first i u v t) (W.last i u v t))) else 0 := by
  let f (r : Pt D.m) := onFiber D.M b F (D.output r u v) (D.horiz r u v) (D.central r u v)
  have hc : Cyclic D.M f := fun x y he => onFiber_inv b hf _ _ _ _
    _ _ (D.output_mod u v he) (D.horiz_mod u v he) (D.central_mod u v he)
  rw [System.conditional,pow_add,mul_comm ((D.M:ℝ)^j),mul_assoc]
  have he (r : Pt D.m) :
      (if Matches D.M (D.site r u v) i ∧ Matches D.M (D.output r u v) b then
        F (D.horiz r u v) (D.central r u v) else 0) =
      if Matches D.M (D.site r u v) i then f r else 0 := by
    by_cases h : Matches D.M (D.site r u v) i <;> simp [h,f,onFiber]
  simp_rw [he]
  rw [W.spatial i u v hc]
  split
  · exact mul_left_comm _ _ _
  · exact mul_zero _

end Inverse

/-- Finite-modulus version of (7) in DQ, with the weighted moment.
g and A are fixed across every site and all actual inputs. -/
structure Transport (W : Inverse D) (x : ℝ) where
  g : Pt D.m → ℕ
  A : Fin k → Pt a
  pos : ∀ t, 0 < g t
  divides : ∀ t, g t ∣ D.M
  moment : avg (cube D.m D.M) (fun t => (D.h:ℝ)^j * (g t:ℝ)^a * (g t:ℝ)) ≤ exp (x^150)
  shift : ∀ (i : Pt j) (u : Pt s) (v : Pt n) (y : Pt a) (φ : Pt a → Pt d → Pt k → ℝ),
    Invariant D.M φ →
    avg (cube D.m D.M) (fun t => φ (W.out i u v t) (W.first i u v t) (W.last i u v t)) =
      avg (cube D.m D.M) (fun t =>
        φ (W.out i u v t + times (g t) y) (W.first i u v t)
          (W.last i u v t + linear A (times (g t) y)))

end DQ
end FourTerm
