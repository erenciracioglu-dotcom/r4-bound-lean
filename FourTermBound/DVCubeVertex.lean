module

public import FourTermBound.DVCubeForm

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}

def vertex (v : Option ι → κ → ℤ) (s : Finset ι) : κ → ℤ :=
  v none + ∑ i ∈ s, v (some i)

def Fixed (Z : Space W κ) (v : Option ι → κ → ℤ) :=
  ∀ s, readAt Z.val (vertex v s) = 0

lemma Fixed.root (h : Fixed Z v) : cross Z (v none) (v none) = 0 := by
  rw [cross_diag]
  simpa [vertex] using h ∅

lemma Fixed.first (h : Fixed Z v) (i : ι) :
    cross Z (v none) (v (some i)) + cross Z (v (some i)) (v none)
      + cross Z (v (some i)) (v (some i)) = 0 := by
  have e := h {i}
  simp only [vertex,sum_singleton,← cross_diag,cross_add,cross_add',h.root,zero_add] at e
  rw [add_comm (cross Z (v none) (v (some i))),add_assoc]
  exact e

lemma Fixed.mixed (h : Fixed Z v) {i j : ι} (hij : i ≠ j) :
    cross Z (v (some i)) (v (some j)) = 0 := by
  have e := h {i,j}
  have a := h.first i
  have b := h.first j
  simp only [vertex,sum_insert (show i ∉ ({j}:Finset ι) by simpa using hij),sum_singleton,
    ← cross_diag,cross_add,cross_add',h.root,zero_add,cross_swap Z (v (some j)) (v (some i))] at e
  funext k
  have e' := congrFun e k
  have a' := congrFun a k
  have b' := congrFun b k
  simp only [Pi.add_apply,Pi.zero_apply] at e' a' b' ⊢
  linarith only [e',a',b']

lemma Fixed.paired (h : Fixed Z v) (i : ι) (a c : κ → ℤ) (R : κ → κ → Pt d) :
    test R a c (cross Z (v none) (v (some i)))
    + test R a c (cross Z (v (some i)) (v none))
    + test R a c (cross Z (v (some i)) (v (some i))) = 0 := by
  change evaluate (contract R a c) _ + evaluate (contract R a c) _ + evaluate (contract R a c) _ = 0
  rw [← map_add,← map_add,h.first,map_zero]

end Cube
end DM
end FourTerm
