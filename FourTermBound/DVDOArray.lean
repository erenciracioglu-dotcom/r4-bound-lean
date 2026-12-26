module

public import FourTermBound.DVDOJoint

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

open FiberSum.LinearMesh
variable {u : Inputs A}

def siteTable (X : Table A.total j) (u : Inputs A) : Table I.n j :=
  fun i => linear (rows X) (u.1 i + u.2 i)

theorem read_table (X : Table A.total j) (u : Inputs A) (s : Face j) :
    site (I:=I) (siteTable X u) s = A.place u (point (rows X) s) := by
  funext i
  rw [site,face_eq,atFace,← sum_bits]
  change (∑ a ∈ bits s, ∑ k, (u.1 i k + u.2 i k)*hom (rows X) a k) = _
  rw [sum_comm]
  simp only [← Finset.mul_sum,← vertex_bits, Fintype.sum_option,hom_none,hom_some,
    mul_one,Chart.place]

lemma array_inside (hx : In (rows X) A.box.sites) (hu : u ∈ (A.prior call).nodes) :
    siteTable X u ∈ siteCubes I j := by
  obtain ⟨h₁,h₂⟩ := (A.supported call _).mp hu
  let R : Spatial A := ⟨u.1,u.2,h₁,h₂⟩
  apply mem_cubes.mpr
  intro s
  rw [spatial_set]
  change site (I:=I) (siteTable X u) s ∈ _
  rw [read_table]
  exact R.into (hx s)

include call in
lemma drawn_row (X : Table A.total j) (i : Fin I.n) (z : Col j) :
    avg (Fintype.piFinset (A.choices true i))
      (fun a => avg (Fintype.piFinset (A.choices false i))
        (fun b => if linear (rows X) (a+b) = z then (1:ℝ) else 0)) = rowProb X i z := by
  have hd (k) : 1 ≤ A.mesh i k := (one_le_exp (by positivity)).trans (A.mesh_large call i k)
  have he := Trap.vector_avg hd (A.sum_within i)
    (fun v => if linear (rows X) v = z then (1:ℝ) else 0)
  rw [rowProb,Split.event]
  simp only [mul_affine]
  exact he

theorem drawn_table (X : Table A.total j) (Z : Table I.n j) :
    (A.prior call).prob (fun u => siteTable X u = Z) = spatialProb X Z := by
  rw [Rule.prob,A.prior_apply]
  refine Eq.trans ?_ ((Trap.pi_pair (fun i => Fintype.piFinset (A.choices true i))
    (fun i => Fintype.piFinset (A.choices false i)) (fun i a b =>
      if linear (rows X) (a+b)=Z i then (1:ℝ) else 0)).trans
    (prod_congr rfl fun i _ => drawn_row call X i (Z i)))
  apply avg.congr
  intro s _
  apply avg.congr
  intro t _
  apply Eq.trans _ (Trap.mask (siteTable X (s,t)) Z)
  split_ifs <;> rfl

end LiftLaw
end DN
end FourTerm
