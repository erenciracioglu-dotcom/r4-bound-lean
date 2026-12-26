module

public import FourTermBound.DVCloseAtOne

@[expose] public section

/-!
# A close column on a box with one long edge

Written by Claude (step C4 for `SampleContacts`; DH section 3 on the kept
variables). Astra's `Cluster.Common.close` is stated for a sampling box with
`Sides J N`. Its proof uses, for the column `j` in question, only `0 < N` and
`N ≤ 4 * edge J j`. Here it is repeated with these two facts as hypotheses,
so that it applies to a box of any dimension and with the full length of the
variable `j` in the role of `N`.
-/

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

/-- `entry_price` with the two facts about the edge `j` as hypotheses. -/
lemma entry_price_long {x : ℝ} (hn : 0 < N) (hj : (N:ℝ) ≤ 4*edge J j) (hL : 10 ≤ L)
    (hp : (p:ℝ) ≤ exp L) (hx : (edge J j:ℝ)*|x| ≤ exp (L+(L+L))) :
    |p*x| ≤ DD.tolerance L N := by
  rw [DD.tolerance,le_div_iff₀ (by positivity),abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (p:ℝ)*|x|)).trans
  rw [show (p:ℝ)*|x| * (4*edge J j) = 4*p*(edge J j*|x|) by ring]
  apply (mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp L,hL] : 4 ≤ exp L) hp
    (by positivity) (exp_pos _).le) hx (by positivity) (by positivity)).trans
  simp only [← exp_add]
  rw [exp_le_exp]
  linarith only [hL]

namespace Cluster

/-- `Common.close` for a box of any dimension: the column `j` of the path is
close, after multiplication by a small denominator, at the tolerance of any
`N` with `N ≤ 4 * edge J j`. -/
lemma Common.close_long {C : Cluster n d k f} (hC : C.Valid G L)
    (V : C.Common G H₀ J L P g₀) (hn : 0 < N) (hL : 10 ≤ L) (j : Fin J.n)
    (hj : (N:ℝ) ≤ 4*edge J j) :
    ∃ p ∈ denominators L, closeColumn C.M C.X p N L j P := by
  have hx : Slow J (L+(L+L)) (matrixLine C.M V.E) := V.Es.rows hC.count hC.plane
  obtain ⟨q,hq,hd,U,hU,_⟩ := V.Rr.rows C.M
  refine ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hd⟩,fun i hi => ⟨U (axis j) i,?_⟩⟩
  have he := row_pairing (M:=C.M) (x:=C.X (motion P.1 (axis j)))
    (y:=V.E (axis j)) (z:=V.R (axis j)) (V.fast (axis j)) hi
  have hz : rowsMap C.M (V.R (axis j)) i = (U (axis j) i:ℝ) / q :=
    congrFun (hU (axis j)) i
  have hc : (q:ℝ) * matrixLine C.M C.X (motion P.1 (axis j)) i - U (axis j) i =
      q * matrixLine C.M V.E (axis j) i := by
    change (q:ℝ)*rowsMap C.M (C.X (motion P.1 (axis j))) i - _ =
      q*rowsMap C.M (V.E (axis j)) i
    rw [he,hz,mul_add,mul_div_cancel₀ _ (by positivity),add_sub_cancel_right]
  rw [hc]
  exact entry_price_long hn hj hL hd (axis_bound hx j i)

end Cluster

end DH
end FourTerm
