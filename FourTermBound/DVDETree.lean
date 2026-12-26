module

public import FourTermBound.DVDEProgress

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

/-- The permitted additional observations may depend on the current modulus. -/
def Allowed (b : ℝ) (ask : ℕ → ℕ → Prop) (D q : ℕ) :=
  0 < q ∧ (q:ℝ) ≤ exp (b^6) ∧ ask D q

def Flat (I : Box) (b : ℝ) (ask : ℕ → ℕ → Prop) (f : Pt I.n → ℝ)
    (D : ℕ) (o : Pt I.n) :=
  ∀ q, Allowed b ask D q → ∀ V W, Child I D o q V → Child I D o q W →
    gap V W (fun x => (f x:ℂ)) < 10*exp (-(b^4))

/-- A tree of observations. Each split includes every compatible residue vector. -/
inductive Tree (I : Box) (b : ℝ) (ask : ℕ → ℕ → Prop)
    (done : ℕ → Pt I.n → Prop) : ℕ → Pt I.n → ℕ → Prop where
  | stop {D t : ℕ} {o : Pt I.n} : done D o → Tree I b ask done D o t
  | split {D t q : ℕ} {o : Pt I.n} : Allowed b ask D q →
      (∀ p, Matches D p o → Tree I b ask done (D*q) p t) → Tree I b ask done D o (t+1)

lemma grow (h : Setting I b) (hf : Data F b) (hw : Window b D e)
    (C : Position I b F g D o e) (ht : e+t = depth b) :
    Tree I b ask (Flat I b ask (g.test F)) D o t := by
  induction t generalizing D o e with
  | zero =>
    have he := C.end_bound h hf
    omega
  | succ t ih =>
    by_cases hh : Flat I b ask (g.test F) D o
    · exact .stop hh
    unfold Flat at hh
    push Not at hh
    obtain ⟨q,hq,V,W,hv,hw',hm⟩ := hh
    have hn := hw.next (C.end_bound h hf) hq.1 hq.2.1
    refine .split hq ?_
    intro p hp
    obtain ⟨C'⟩ := C.progress h hf hw.pos hq.1 hq.2.1 (hn.total h.base) hv hw' hm hp
    exact ih hn C' (by omega)

theorem tree (h : Setting I b) (hf : Data F b) (g : Orbit I.n d k)
    (ask : ℕ → ℕ → Prop) (hd : 0 < D) (hc : (D:ℝ) ≤ exp (b^6)) (o : Pt I.n) :
    Tree I b ask (Flat I b ask (g.test F)) D o (depth b) := by
  obtain ⟨C⟩ := initial h hf g D o
  exact grow h hf (Window.start hd hc) C (zero_add _)

end Branch

end DE
end FourTerm
