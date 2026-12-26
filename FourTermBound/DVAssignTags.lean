module

public import FourTermBound.DVLabelEvents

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
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Cubes Cubes.Count
variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)


variable (call : Call p C δ w t I f U) {r : ℝ}
    {V : Progressions A.total} {W : Table I.n 0 → ℂ}

variable {J' : Segment A b} {R' : Drawn A}

def smallWord [NeZero q] (e : Assign A 0 q) : Pt A.small.n :=
  fun i => (e (Fin.natAdd A.large.n i) none).val
def largeWord [NeZero q] (e : Assign A 0 q) : Pt A.large.n :=
  fun i => (e (Fin.castAdd A.small.n i) none).val

lemma match_zero {m : ℕ} {x y : Pt m} (he : ∀ i, (x i:ZMod q) = y i) :
    Matches q x y := by
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,he,sub_self]

lemma tag_matches [NeZero q] :
    Matches q u (smallWord (tagAt A q u v)) ∧
    Matches q v (largeWord (tagAt A q u v)) := by
  constructor
  · apply match_zero
    intro i
    simp [smallWord,tagAt,Series.congruent,Series.reduce,both,dotTable,Fin.append_right]
  apply match_zero
  intro i
  simp [largeWord,tagAt,Series.congruent,Series.reduce,both,dotTable,Fin.append_left]

variable (G : DQ.Branch (J.raw R))

def modulusOf := J.V.step*G.g
lemma pos : 0 < modulusOf J R G := Nat.mul_pos J.V.positive G.pos

def permit (e : Assign A 0 (modulusOf J R G)) (x : Pt I.n) :=
  let : NeZero (modulusOf J R G) := ⟨(pos J R G).ne'⟩
  G.agree x (linear A.deck (LiftLaw.height A x)) (smallWord e) (largeWord e)

lemma permit_iff : permit J R G (tagAt A (modulusOf J R G) u v) x ↔
    G.agree x (linear A.deck (LiftLaw.height A x)) u v := by
  let : NeZero (modulusOf J R G) := ⟨(pos J R G).ne'⟩
  obtain ⟨hs,hl⟩ := tag_matches (q:=modulusOf J R G) u v
  exact (G.agree_congr (Matches.same _ _) (Matches.same _ _) hs hl).symm

lemma permit_congr {x y : Pt I.n} (he : matchesAt A (modulusOf J R G) x y)
    (e : Assign A 0 (modulusOf J R G)) : permit J R G e x ↔ permit J R G e y :=
  G.agree_congr (match_zero he.1) ((match_zero he.2).linear _)
    (Matches.same _ _) (Matches.same _ _)

end Segment
end DN
end FourTerm
