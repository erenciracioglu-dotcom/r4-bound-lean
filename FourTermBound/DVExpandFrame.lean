module

public import FourTermBound.DVInsertFamily
public import FourTermBound.DVAffineRecovery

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

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)} {L B : ℝ}
  {K₀ : Vec d →ₗ[ℝ] Vec d}

/-- An integral parametrization of the subspace K of DH §3.
Zero columns permit a fixed number of horizontal parameters. -/
structure Param (K₀ : Vec d →ₗ[ℝ] Vec d) (L : ℝ) : Prop where
  integral : ∀ p : Pt d, ∃ z : Pt d, K₀ (asReal p) = asReal z
  size : ∀ u : Vec d, ∀ t : ℝ, 0 ≤ t → Bounded u t → Bounded (K₀ u) (exp L * t)

def expand (k q : ℕ) (K₀ : Vec d →ₗ[ℝ] Vec d) : Vec (d+k) →ₗ[ℝ] Signal.Pair d k where
  toFun u := (K₀ ((q:ℝ) • fun j => u (Fin.castAdd k j)),fun j => u (Fin.natAdd d j))
  map_add' x y := by
    change (K₀ ((q:ℝ) • ((fun j : Fin d => x (Fin.castAdd k j)) +
      (fun j => y (Fin.castAdd k j)))),_) = _
    rw [smul_add,map_add]
    rfl
  map_smul' a x := by
    change (K₀ ((q:ℝ) • (a • fun j : Fin d => x (Fin.castAdd k j))),_) = _
    rw [smul_comm,map_smul]
    rfl

def combine (q : ℕ) (x : Vec d) (z : Vec k) : Vec (d+k) :=
  Fin.append ((q:ℝ)⁻¹ • x) z

lemma expand.combine (hq : 0 < q) (x : Vec d) (z : Vec k) :
    expand k q K₀ (DH.combine q x z) = (K₀ x,z) := by
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,DH.combine,Fin.append_left,
    Fin.append_right]
  rw [smul_inv_smul₀ (by exact_mod_cast hq.ne')]

lemma combine.affine {x : Pt m → Vec d} {z : Pt m → Vec k}
    (hx : Phase.Coordinates x) (hz : Phase.Coordinates z) :
    Phase.Coordinates fun i => combine q (x i) (z i) := by
  intro i
  cases i using Fin.addCases with
  | left j =>
    simp only [combine,Fin.append_left,Pi.smul_apply,smul_eq_mul]
    exact (hx j).mul_left _
  | right j =>
    simp only [combine,Fin.append_right]
    exact hz j

end DH
end FourTerm
