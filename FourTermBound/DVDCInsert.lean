module

public import FourTermBound.DVGroup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open Grid
variable {n m d k : ℕ} {u v r B : ℝ} {G : Law d k} {F : Test d k} {g : Orbit n d k}

namespace Extra

def rest {α : Type} (x : Fin (d+1) → α) (i : Fin d) := x i.succ

def expand (M : Fin d → Pt d) : Fin (d+1) → Pt (d+1) :=
  Fin.cons 0 (fun i => Fin.cons 0 (M i))

lemma expand_sum (M : Fin d → Pt d) (x y : Vec (d+1)) :
    ∑ i, ∑ j, (expand M i j:ℝ)*x i*y j =
      ∑ i, ∑ j, (M i j:ℝ)*rest x i*rest y j := by
  simp [Fin.sum_univ_succ,expand,rest]

def enlarge (G : Law d k) : Law (d+1) k where
  Ω i := expand (G.Ω i)
  alternating x i := (expand_sum _ x x).trans (G.alternating (rest x) i)

lemma enlarge_cross (G : Law d k) (x y : Vec (d+1)) :
    (enlarge G).cross x y = G.cross (rest x) (rest y) :=
  funext fun _ => expand_sum _ _ _

lemma coeff (h : Data F B) (i j l) : |((enlarge F.G).Ω i j l:ℝ)| ≤ exp B := by
  cases j using Fin.cases with
  | zero => simp [enlarge,expand,(exp_pos B).le]
  | succ a =>
    cases l using Fin.cases with
    | zero => simp [enlarge,expand,(exp_pos B).le]
    | succ b => simpa [enlarge,expand] using h.coeff i a b

structure Unit (ψ : ℝ → ℝ) : Prop where
  cap : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1
  period : ∀ x (z : ℤ), ψ (x+z) = ψ x
  lip : ∀ x y, |ψ x - ψ y| ≤ 2 * |x-y|

variable {ψ : ℝ → ℝ}

def put (F : Test d k) (h : Unit ψ) : Test (d+1) k where
  G := enlarge F.G
  F x z := ψ (x 0) * F.F (rest x) z
  cap x z :=
    ⟨mul_nonneg (h.cap _).1 (F.cap _ _).1,
     (mul_le_of_le_one_left (F.cap _ _).1 (h.cap _).2).trans (F.cap _ _).2⟩
  invariant x z b c := by
    rw [enlarge_cross,Pi.add_apply,asReal,h.period]
    exact congrArg (ψ (x 0) * ·) (F.invariant (rest x) z (rest b) c)

end Extra

end DC
end FourTerm
