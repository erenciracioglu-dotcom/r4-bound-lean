module

public import FourTermBound.DVSeriesBounds
public import FourTermBound.DVCubeRead

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {B : Block j l} {r : Test j l} {x : Pos j → ℤ}

def evaluates (s : Face j) : (Pos j → ℤ) →+ ℤ where
  toFun v := result v s
  map_zero' := by simp [result]
  map_add' u v := by
    have he (i k : Fin j) :
        (if h : i < k then (u+v) (.inr ⟨(i,k),h⟩) else 0) =
          (if h : i < k then u (.inr ⟨(i,k),h⟩) else 0) +
          (if h : i < k then v (.inr ⟨(i,k),h⟩) else 0) := by
      split <;> simp
    simp only [result,he]
    simp only [Pi.add_apply,sum_add_distrib]
    ring

lemma linear_read (s : Face j) (x : Col j) : evaluates s (linear x) = atFace x s := by
  change result _ _ = _
  simp [result,linear,atFace]

lemma product_read (s : Face j) (x y : Col j) :
    evaluates s (productCol x y) = atFace x s * atFace y s := by
  change result (collect j _) _ = _
  rw [← read_collect]
  simp only [tensor,← mul_sum,← sum_mul,sum_bits,atFace]

theorem poly_read (u : Batch j l) (s : Face j) :
    result (poly u) s =
      atFace u.1 s + ∑ i, atFace (u.2 i).1 s * atFace (u.2 i).2 s := by
  change evaluates s _ = _
  simp only [poly,map_add,map_sum,linear_read,product_read]

def noBase (B : Block j l) : Block j l := {B with base := {0}}

lemma Valid.noBase (p : Valid B L S a) : Valid (Series.noBase B) L S a where
  order := p.order
  many := p.many
  low := p.low
  scale := p.scale
  size := p.size
  total := p.total
  lin := singleton_nonempty _
  head := by
    intro u hu i
    rw [mem_singleton.mp hu]
    simpa using (zero_le_one.trans p.scale)
  left := p.left
  right := p.right

end Series
end Cubes
end FourTerm
