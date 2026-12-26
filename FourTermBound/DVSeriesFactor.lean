module

public import FourTermBound.DVSeriesBlock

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

def simple (ν : Pos j → ℝ) (r : Test j l) (t : Col j) :=
  r.lin t * wave (summand ν (linear t))

def couple (ν : Pos j → ℝ) (r : Test j l) (i : Fin l) (z : Col j × Col j) :=
  kernel ν (r.x i) (r.y i) z.1 z.2

lemma split_poly (ν : Pos j → ℝ) (r : Test j l) (u : Batch j l) :
    r.weight u * wave (summand ν (poly u)) =
      simple ν r u.1 * ∏ i, couple ν r i (u.2 i) := by
  simp only [Test.weight,poly,map_add,map_sum,wave.add,wave.sum,simple,couple,kernel,
    prod_mul_distrib]
  change r.lin _ * ((∏ i, r.x i (u.2 i).1) * (∏ i, r.y i (u.2 i).2)) *
    (wave _ * ∏ i, wave (phase ν (u.2 i).1 (u.2 i).2)) = _
  ring

theorem factor (B : Block j l) (r : Test j l) (M : ℕ) (x : Pos j → ℤ) :
    transform B.all r.weight poly M x =
      cavg B.base (simple (point M x) r) *
        ∏ i, bilinear (B.left i) (B.right i) (point M x) (r.x i) (r.y i) := by
  simp only [transform,Block.all,split_poly,joint,cavg.mul]
  rw [joint_pi (fun i => B.left i ×ˢ B.right i) (couple (point M x) r),cavg.mul_right]
  simp only [joint,couple,bilinear]

lemma pick (hl : 0 < l) (f : Fin l → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : exp (-b) ≤ ∏ i, f i) : ∃ i, exp (-(b/l)) ≤ f i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f ⟨⟨0,hl⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  have hu := h.trans (prod_le_prod₀ (fun i _ => hf i) hi)
  rw [prod_const,card_univ,Fintype.card_fin] at hu
  by_contra! h'
  have hc := pow_lt_pow_left₀ h' (hf i) hl.ne'
  rw [← exp_nat_mul,mul_neg,mul_div_cancel₀ _ (by exact_mod_cast hl.ne')] at hc
  exact hu.not_gt hc

lemma one_pair (hl : 0 < l) (hb : B.base.Nonempty)
    (h : exp (-b) ≤ ‖transform B.all r.weight poly M x‖) :
    ∃ i, exp (-(b/l)) ≤ ‖bilinear (B.left i) (B.right i) (point M x) (r.x i) (r.y i)‖ := by
  rw [factor,norm_mul,norm_prod] at h
  have ht : ‖cavg B.base (simple (point M x) r)‖ ≤ 1 := cavg.norm_le hb (by
    intro u _
    rw [simple,norm_mul,wave.norm,mul_one]
    exact r.lin_le u)
  exact pick hl _ (fun _ => norm_nonneg _) (h.trans (mul_le_of_le_one_left (by positivity) ht))

end Series
end Cubes
end FourTerm
