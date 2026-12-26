module

public import FourTermBound.DVScreen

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

open LiftLaw.ScalarWeight
variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {a₁ a₂ c₁ c₂ t₀ : ℝ} {l₁ l₂ l₃ : ℕ}

variable {x' y' : Pt I.n}

namespace Smooth
variable (S : J.Smooth R (b^3))

variable (G : DQ.Branch (J.raw R)) (e : Assign A 0 (modulusOf J R G))

def part (x : Pt I.n) := S.front h x *
  (avg J.smallPart.support fun u => avg J.large.support fun v =>
    if G.agree x (linear A.deck (LiftLaw.height A x)) u v then price A x u v else 0)

lemma screen_at :
    S.screen h G e (dotTable x) =
    if permit J R G e x then (S.front h x:ℂ) else 0 := by
  simp only [screen,site,dot_face]

theorem branch_sum [NeZero (modulusOf J R G)] :
    (∑ e, S.screen h G e (dotTable x) *
        outputAvg A J.V e (reads A x)) = (S.part h G x:ℂ) := by
  simp only [part,Complex.ofReal_mul,← cavg.cast,event,← cavg.mul]
  rw [DJ.sum_cavg]
  apply cavg.congr
  intro u _
  rw [DJ.sum_cavg]
  apply cavg.congr
  intro v _
  rw [sum_eq_single_of_mem (tagAt A (modulusOf J R G) u v) (mem_univ _)]
  · rw [ite_eq_left rfl,screen_at,permit_iff]
    split <;> simp
  intro e _ he
  rw [ite_eq_right (Ne.symm he),mul_zero]

lemma one_part :
    G.mass * S.part h G x = S.front h x *
      (avg J.smallPart.support fun u => avg J.large.support fun v =>
        price A x u v * G.mask x (linear A.deck (LiftLaw.height A x)) u v) := by
  rw [part,mul_left_comm,← avg.mul]
  congr 1
  apply avg.congr
  intro u _
  rw [← avg.mul]
  apply avg.congr
  intro v _
  rw [DQ.Branch.mask]
  split <;> ring

theorem all_parts :
    S.value h x = S.table.Q.apply fun i => (S.table.branch i).mass *
      S.part h (S.table.branch i) x := by
  simp_rw [one_part]
  rw [Rule.mul]
  have ht : S.value h x = S.front h x * S.labels x := by
    unfold value front
    ring
  rw [ht,labels]
  congr 1
  rw [Rule.avg_comm]
  apply avg.congr
  intro u _
  rw [Rule.avg_comm]
  apply avg.congr
  intro v _
  rw [Rule.mul]
  rfl

end Smooth
end Segment
end DN
end FourTerm
