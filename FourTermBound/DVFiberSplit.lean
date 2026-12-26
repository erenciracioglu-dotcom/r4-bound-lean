module

public import FourTermBound.DVTrapProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix LinearMesh
namespace Split
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
  (e : α ↪ ι) (R : Matrix α ι ℤ) {d : ι → ℝ} {a Y δ : ℝ} {w : ι → ℤ → ℝ}

abbrev Free (e : α ↪ ι) := {i : ι // i ∉ Set.range e}
def incl (e : α ↪ ι) : Free e → ι := Subtype.val

def order : α ⊕ Free e ≃ ι :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (Free e))).trans (Equiv.sumCompl fun i => i ∈ Set.range e)

def join (x : Free e → ℤ) (v : α → ℤ) (i : ι) : ℤ :=
  Sum.elim v x ((order e).symm i)

omit [DecidableEq α] [Fintype ι] in
lemma fst (x : Free e → ℤ) (v : α → ℤ) (i) : join e x v (e i) = v i := by
  change Sum.elim v x ((order e).symm (order e (.inl i))) = v i
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq α] [Fintype ι] in
lemma snd (x : Free e → ℤ) (v : α → ℤ) (i) : join e x v (incl e i) = x i := by
  change Sum.elim v x ((order e).symm (order e (.inr i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq α] [Fintype ι] in
lemma split (u : ι → ℤ) : join e (u ∘ incl e) (u ∘ e) = u := by
  funext i
  obtain ⟨j,rfl⟩ := (order e).surjective i
  cases j with
  | inl j => exact fst _ _ _ _
  | inr j => exact snd _ _ _ _

def left := R.submatrix id e
def right := R.submatrix id (incl e)

omit [DecidableEq α] in
lemma mul (u : ι → ℤ) :
    R.mulVec u = (left e R).mulVec (u ∘ e) + (right e R).mulVec (u ∘ incl e) := by
  funext i
  exact ((order e).sum_comp (fun j => R i j*u j)).symm.trans (Fintype.sum_sum_type _)

lemma image_eq : lattice (left e R) (right e R) = R.mulVecLin.toAddMonoidHom.range := by
  ext z
  rw [mem_lattice,AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x,v,rfl⟩
    refine ⟨join e x v,?_⟩
    change R.mulVec _ = _
    rw [mul e]
    simp only [Function.comp_def,fst,snd]
  rintro ⟨u,rfl⟩
  exact ⟨u ∘ incl e,u ∘ e,(mul e R u).symm⟩

omit [DecidableEq α] in
lemma prod (u : ι → ℤ) (w : ι → ℤ → ℝ) :
    (∏ i, w i (u i)) = (∏ j, w (e j) (u (e j))) * (∏ j, w (incl e j) (u (incl e j))) :=
  ((order e).prod_comp (fun i => w i (u i))).symm.trans (Fintype.prod_sum_type _)

end Split
end FiberSum
end FourTerm
