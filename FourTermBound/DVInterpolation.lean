module

public import FourTermBound.DVPolynomialStep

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


def Bridge (P : Vec n → Prop) (L : ℝ) (x y : Vec n) : Prop :=
  P x ∧ P y ∧ ∃ z, P (go x z L) ∧ P (go x z (2*L)) ∧ P (go y z L) ∧ P (go y z (2*L))

variable {P : Vec n → Prop} {Q : Vec m → Prop} {x y : Vec n} {u v : Vec m}

lemma one (x y : Vec n) : go x y 1 = y := by ext; simp [go]
lemma zero (x y : Vec n) : go x y 0 = x := by ext; simp [go]

lemma step_bound (F : Form n) (h : ∀ x, P x → |F.eval x| ≤ E)
    (hL : 1 ≤ L) (h₀ : P x) (h₁ : P (go x y L)) (h₂ : P (go x y (2*L))) :
    L * |F.eval y - F.eval x| ≤ 5*E := by
  have hh := (eval_along F x y).step hL (by rw [zero];exact h _ h₀)
    (h _ h₁) (h _ h₂)
  rwa [zero,one] at hh

lemma Bridge.variation (hb : Bridge P L x y) (F : Form n) (h : ∀ x, P x → |F.eval x| ≤ E)
    (hL : 1 ≤ L) :
    L * |F.eval y - F.eval x| ≤ 10*E := by
  obtain ⟨hx,hy,z,a,b,c,d⟩ := hb
  have h₁ := step_bound F h hL hx a b
  have h₂ := step_bound F h hL hy c d
  have hh := mul_le_mul_of_nonneg_left (abs_sub_le (F.eval y) (F.eval z) (F.eval x))
    (show 0 ≤ L by linarith only [hL])
  rw [abs_sub_comm (F.eval y) (F.eval z)] at hh
  linarith only [hh,h₁,h₂]

lemma append_go (x y : Vec n) (u v : Vec m) (r : ℝ) :
    go (Fin.append x u) (Fin.append y v) r = Fin.append (go x y r) (go u v r) := by
  funext i
  cases i using Fin.addCases <;> simp [go]

lemma Bridge.append (h : Bridge P L x y) (k : Bridge Q L u v)
    {R : Vec (n+m) → Prop} (ha : ∀ x u, P x → Q u → R (Fin.append x u)) :
    Bridge R L (Fin.append x u) (Fin.append y v) := by
  obtain ⟨hx,hy,z,a,b,c,d⟩ := h
  obtain ⟨hu,hv,w,e,f,g,i⟩ := k
  refine ⟨ha _ _ hx hu,ha _ _ hy hv,Fin.append z w,?_⟩
  simp only [append_go]
  exact ⟨ha _ _ a e,ha _ _ b f,ha _ _ c g,ha _ _ d i⟩

end DN.Stretch
end FourTerm
