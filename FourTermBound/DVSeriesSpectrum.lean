module

public import FourTermBound.DVSeriesFactor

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

structure Wide (s : Finset (Col j)) (L : ℕ) (a : ℝ) : Prop where
  full : s.Nonempty
  sub : s ⊆ pool j L
  ratio : ((pool j L).card:ℝ) ≤ exp (8*a)*s.card

structure Valid (B : Block j l) (L : ℕ) (S a : ℝ) : Prop where
  order : j ≤ 3
  many : 40000 ≤ l
  low : 100 ≤ a
  scale : 1 ≤ S
  size : S ≤ exp (4*a)*(L:ℝ)^2
  total : l*(L:ℝ)^2 ≤ S
  lin : B.base.Nonempty
  head : ∀ u ∈ B.base, ∀ k, |(u k:ℝ)| ≤ S
  left : ∀ i, Wide (B.left i) L a
  right : ∀ i, Wide (B.right i) L a

namespace Valid
variable (p : Valid B L S a)
include p

lemma present : B.all.Nonempty := by
  apply p.lin.product
  apply Fintype.piFinset_nonempty.mpr
  intro i
  exact (p.left i).full.product (p.right i).full

theorem spectrum (r : Test j l) :
    Spectrum j l (period S a) S a (transform B.all r.weight poly (period S a)) := by
  have hp := safe p.low p.scale
  refine ⟨p.order,p.many,p.low,p.scale,hp.pos,hp.hi,?_,?_⟩
  · intro x _
    apply cavg.norm_le p.present
    intro u _
    rw [norm_mul,wave.norm,mul_one]
    exact r.bound _
  intro h hh x _ he
  obtain ⟨i,hi⟩ := one_pair (by have := p.many; omega) p.lin he
  have hx := p.left i
  have hy := p.right i
  exact pair_approx p.low (by positivity) p.scale p.size hx.full hy.full hx.sub hy.sub
    hx.ratio hy.ratio (r.x_le i) (r.y_le i) hi

end Valid
end Series
end Cubes
end FourTerm
