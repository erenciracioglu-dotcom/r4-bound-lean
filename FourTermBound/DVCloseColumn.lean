module

public import FourTermBound.DVManyEntries
public import FourTermBound.DVGapDense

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

def matrixLine (M : DK.Frame f) (X : Line n f) : Line n f :=
  (rowsMap M).toAddMonoidHom.comp X

def closeColumn (M : DK.Frame f) (X : Line n f) (p N : ℕ) (L : ℝ)
    (j : Fin m) (P : DI.Sample.Path n m) :=
  ∀ i, i ∉ M.free → ∃ z : ℤ,
    |(p:ℝ)*matrixLine M X (motion P.1 (axis j)) i - z| ≤ DD.tolerance L N

lemma long_fraction (hs : Sides J N) (hN : 4 ≤ N) (j : Fin J.n) :
    (N:ℝ) ≤ 4*edge J j := by
  have hh := hs.half j
  unfold edge
  exact_mod_cast (by omega : N ≤ 4*(J.H j-1))

lemma entry_price {x : ℝ} (hs : Sides J N) (hN : 4 ≤ N) (hL : 10 ≤ L)
    (hp : (p:ℝ) ≤ exp L) (hx : (edge J j:ℝ)*|x| ≤ exp (L+(L+L))) :
    |p*x| ≤ DD.tolerance L N := by
  have hn : 0 < N := hs.nonzero
  rw [DD.tolerance,le_div_iff₀ (by positivity),abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (long_fraction hs hN j)
    (by positivity : 0 ≤ (p:ℝ)*|x|)).trans
  rw [show (p:ℝ)*|x| * (4*edge J j) = 4*p*(edge J j*|x|) by ring]
  apply (mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp L,hL] : 4 ≤ exp L) hp
    (by positivity) (exp_pos _).le) hx (by positivity) (by positivity)).trans
  simp only [← exp_add]
  rw [exp_le_exp]
  linarith only [hL]

lemma row_pairing {M : DK.Frame f} {x y z : Vec f} (h : M.space.mem (x-y-z))
    {i : Fin f} (hi : i ∉ M.free) :
    rowsMap M x i = rowsMap M y i + rowsMap M z i := by
  have hh : rowsMap M (x-y-z) i = 0 := (M.mem _).mp h _ hi
  simp only [map_sub,Pi.sub_apply] at hh
  linarith only [hh]

end DH
end FourTerm
