module

public import FourTermBound.DVCloseAtOne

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


variable {j : Fin J.n} {X : Line n f}


variable {Y : Line I.n f} {w : Pt I.n → ℝ}

def Approximates (M : DK.Frame f) (X : Line n f) (U : Fin n → ℕ) (N : ℕ) (L : ℝ) :=
  ∀ i, i ∉ M.free → ∀ l : Fin n,
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*L) ∧
      ∃ z : ℤ, (U l:ℝ)*N*|matrixLine M X (axis l) i-z/q| ≤ exp (20*L)

lemma coefficient_estimate (hN : 0 < N) (hL : 10 ≤ L) (hn : 20*L ≤ log N)
    (hu : ∀ i, N ≤ U i) (hp : p ∈ denominators L)
    (hc : exp (-(3*L)) < (rule I J.n U).prob (closeColumn M₀ Y p N L j)) :
    Approximates M₀ Y U N L := by
  intro i hi l
  obtain ⟨P,s,hs,hf,he⟩ := many_entries l j hc
  obtain ⟨hp',hb⟩ := mem_Icc.mp hp
  refine DD.dense (c:=(p:ℝ)*matrixLine M₀ Y (motion (vary l j P 0).1 (axis j)) i)
    hL hN hn (hu l) hp' ((Nat.cast_le.mpr hb).trans (Nat.floor_le (exp_pos _).le))
    hs hf ?_
  intro x hx
  obtain ⟨z,hz⟩ := he x hx i hi
  refine ⟨z,?_⟩
  rw [column_linear,mul_add,mul_left_comm] at hz
  exact hz

namespace Cluster

lemma denom_window (hL : 10 ≤ L) :
    ((denominators L).card:ℝ)*exp (-(3*L)) < exp (-L) := by
  rw [denominators,Nat.card_Icc,Nat.add_sub_cancel]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos L).le)
    (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [hL]

variable {C : Cluster I.n A.d A.k f}

lemma common_column (hC : C.Valid A.F.G L) (hs : Sides J N) (hN : 4 ≤ N) (hL : 10 ≤ L)
    (j : Fin J.n) (hp : exp (-L) ≤ (rule I J.n U).prob (available J b L A w C)) :
    ∃ p ∈ denominators L, exp (-(3*L)) <
      (rule I J.n U).prob (closeColumn C.M C.X p N L j) := by
  apply Rule.pigeonhole (fun p => closeColumn C.M C.X p N L j) _ ((denom_window hL).trans_le hp)
  intro P _ h
  obtain ⟨g₀,D,_,⟨V⟩⟩ := h
  exact V.close hC hs hN hL j

end Cluster

end DH
end FourTerm
