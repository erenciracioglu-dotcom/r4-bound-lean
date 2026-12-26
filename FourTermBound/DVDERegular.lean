module

public import FourTermBound.DVDEFullMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}

open DH Control DJ
variable {F : Test d k} {g : Orbit I.n d k} {j : Pt k} {T : Vec d → ℂ}
  {S : DK.Frame k} {U : Forms I.n}

variable {e : ℕ}

variable {ask : ℕ → ℕ → Prop} {f : Pt I.n → ℝ}


lemma Window.more (hw : Window b D e) (hb : 100000000 ≤ b) (hq : (q:ℝ) ≤ exp (b^6)) :
    ((D*q:ℕ):ℝ) ≤ exp (b^34) := by
  have ht : (depth b:ℝ) < b^27+1 := Nat.ceil_lt_add_one (by positivity)
  have he : (e:ℝ) < b^27+1 := lt_of_le_of_lt (Nat.cast_le.mpr hw.time) ht
  rw [Nat.cast_mul]
  apply (mul_le_mul hw.cost hq (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he.le (by positivity : 0 ≤ b^6),
    room hb (by decide : 33 < 34),room hb (by decide : 6 < 33),
    basic hb (by decide : 0 < 6),hb]

/-- Stability on the entire class and every permitted refinement. -/
structure Regular (I : Box) (b : ℝ) (ask : ℕ → ℕ → Prop) (f : Pt I.n → ℝ)
    (D : ℕ) (o : Pt I.n) : Prop where
  positive : 0 < D
  cost : (D:ℝ) ≤ exp (b^34)
  here : (fiber I D o).Nonempty
  all : ∀ q, Allowed b ask D q → ∀ p, Matches D p o →
    ((D*q:ℕ):ℝ) ≤ exp (b^34) ∧ (fiber I (D*q) p).Nonempty ∧
    |avg (fiber I (D*q) p) f - avg (fiber I D o) f| ≤ 12*exp (-(b^4))

lemma Tree.regular (h : Setting I b) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (ht : Tree I b ask (Flat I b ask f) D o t) (hw : Window b D e)
    (he : e+t = depth b) : Tree I b ask (Regular I b ask f) D o t := by
  induction ht generalizing e with
  | stop hn =>
    have ha := hw.total h.base
    refine .stop ⟨hw.pos,ha,present h hw.pos ha _,?_⟩
    intro q hq p hp
    have hs := hw.more h.base hq.2.1
    exact ⟨hs,present h (Nat.mul_pos hw.pos hq.1) hs p,hn.full h hq hw.pos hs hf hp⟩
  | split hq _ ih =>
    refine .split hq fun p hp => ?_
    exact ih p hp (hw.next (by omega) hq.1 hq.2.1) (by omega)

theorem regular (h : Setting I b) (hf : Data F b) (g : Orbit I.n d k)
    (ask : ℕ → ℕ → Prop) (hd : 0 < D) (hc : (D:ℝ) ≤ exp (b^6)) (o : Pt I.n) :
    Tree I b ask (Regular I b ask (g.test F)) D o (depth b) :=
  (tree h hf g ask hd hc o).regular h (fun _ => F.cap _ _) (Window.start hd hc) (zero_add _)

end Branch

end DE
end FourTerm
