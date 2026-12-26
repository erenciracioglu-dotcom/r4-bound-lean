module

public import FourTermBound.DVOuter

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

variable {R : RealSection O}

namespace Outer
variable (D : Outer R M)

abbrev Index (m k n : ℕ) := Fin m ⊕ Fin k ⊕ (Fin k × Fin n)

def total (m k n : ℕ) := Fintype.card (Index m k n)

def ix (m k n : ℕ) : Index m k n ≃ Fin (total m k n) := Fintype.equivFin _

lemma count (m k n : ℕ) : total m k n ≤ (m+k)*(1+n) := by
  simp only [total,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

def entry : Index m k (outside S) → Form R.ℓ :=
  Sum.elim (fun i => (D.X i).front) (Sum.elim (fun i => (D.Z i).front)
    (fun t => (D.Z t.1).mixed t.2))

def extra (j : Fin (total m k (outside S))) : Form R.ℓ := D.entry ((ix _ _ _).symm j)

lemma entry_eq (j : Index m k (outside S)) : D.extra (ix _ _ _ j) = D.entry j := by
  rw [extra,Equiv.symm_apply_apply]

lemma entry_small (j : Index m k (outside S)) (l r : Fin R.ℓ) :
    |(D.entry j).H l r| ≤ hessianPrice p := by
  rcases j with i|i|⟨i,t⟩
  · change |(D.X i).front.H l r| ≤ _
    rw [(D.X i).affine_front (D.affine i)]
    exact (abs_zero.le.trans (exp_pos _).le)
  · exact D.hh i l r
  exact abs_zero.le.trans (exp_pos _).le

def readX (e : Fixed M) (h : Vec (total m k (outside S))) : Vec m :=
  fun j => h (ix _ _ _ (.inl j)) + (D.X j).back.eval (D.args e)

def readZ (e : Fixed M) (h : Vec (total m k (outside S))) : Vec k :=
  fun j => h (ix _ _ _ (.inr (.inl j))) + (D.Z j).back.eval (D.args e) +
    ∑ l, h (ix _ _ _ (.inr (.inr (j,l)))) * D.args e l

def decode (e : Fixed M) (h : Vec (total m k (outside S))) :=
  S.F.read (S.F.G.prod (D.readX e h,D.readZ e h) (R.rightAt M e))

lemma read_cont (e : Fixed M) : Continuous (D.decode e) := by
  have hx : Continuous (D.readX e) := by unfold readX; fun_prop
  have hz : Continuous (D.readZ e) := by unfold readZ; fun_prop
  exact S.data.continuous.comp (S.F.G.cont_prod.comp
    ((hx.prodMk hz).prodMk (continuous_const (y:=R.rightAt M e))))

lemma read_cap (e : Fixed M) (h : Vec (total m k (outside S))) :
    |D.decode e h| ≤ 1 := by
  unfold decode
  rw [abs_of_nonneg (S.F.read_cap _).1]
  exact (S.F.read_cap _).2

end Outer
end DT
end FourTerm
