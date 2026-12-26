module

public import FourTermBound.DVTableDenom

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


open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}


namespace Table
variable (A : Table M X V N L)


def solution (R : Fin f → Vec n) (M : DK.Frame f) : Line n f :=
  (inverse M).toAddMonoidHom.comp (realLine R)

lemma solved (R : Fin f → Vec n) (M : DK.Frame f) (x : Pt n) (i : Fin f) :
    rowsMap M (solution R M x) i = realLine R x i :=
  solves M (realLine R x) i

lemma split (x : Pt n) (i : Fin f) :
    realLine A.error x i + realLine A.discrete x i = realLine (masked M X) x i := by
  simp only [realLine,error,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_mul,sum_sub_distrib]
  abel

def division : Cluster.Division M X where
  E := solution A.error M
  R := solution A.discrete M
  mem x := by
    apply (M.mem _).mpr
    intro i hi
    change rowsMap M (X x - solution A.error M x - solution A.discrete M x) i = 0
    rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,solved,solved]
    change matrixLine M X x i - _ - _ = 0
    rw [← matrix_value M X x i hi,← A.split]
    abel

lemma discrete_at (P : DI.Sample.Path n m) :
    Fractions (denominator M*A.common) (A.division.R.comp (motion P.1)) := by
  obtain ⟨Z,hZ,h⟩ := A.frac.lift A.positive M
  exact ⟨fun y => Z (motion P.1 y),fun y => hZ _,fun l x y e =>
    h l _ _ (Phase.respects _ e)⟩

lemma discrete_cost (P : DI.Sample.Path n m)
    (hf : (f:ℝ) ≤ L) (hg : M.good L) :
    RationalAt (4*f*L+f*(n*(7*L))) (A.division.R.comp (motion P.1)) :=
  ⟨_,Nat.mul_pos (denominator_pos M) A.positive,
    denom_prod (denominator_le hf hg) A.denom,A.discrete_at P⟩

end Table

end DH
end FourTerm
