module

public import FourTermBound.DVStepProduct
public import FourTermBound.DVFewPairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {x y a b : ℝ} {S : ℝ → Prop}


variable {N : ℕ} {V : Progressions n} {i : Fin n}


variable {M : ℕ}



variable {P : Vec n → Prop} {Q : Vec m → Prop}
  {x y : Vec n} {u v : Vec m}

variable {α : Type} {Y : Finset α} {F : Vec n → α}

lemma Span.frozen (h : Span P N x y) (hY : Y.card ^ 2 ≤ N)
    (hF : ∀ s, P s → F s ∈ Y)
    (e : α → ℝ) (he : ∀ u v, LineQuad (fun r => e (F (go u v r)))) :
    e (F x) = e (F y) := by
  obtain ⟨z,hz⟩ := h
  have hx := freeze (g:=fun r => F (go x z r)) hY (fun j hj => hF _ (hz j hj).1) e (he x z)
  have hy := freeze (g:=fun r => F (go y z r)) hY (fun j hj => hF _ (hz j hj).2) e (he y z)
  rw [zero,one] at hx hy
  exact hx.trans hy.symm

lemma with_fixed (u : Vec m) (x y : Vec n) (F : Form (m+n)) :
    LineQuad (fun r => F.eval (Fin.append u (go x y r))) := by
  have hh : ∀ r, go u u r = u := by intro r;ext; simp [go]
  simpa only [append_go,hh] using line_eval F (Fin.append u x) (Fin.append u y)

end DN.Stretch
end FourTerm
