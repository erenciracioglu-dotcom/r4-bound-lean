module

public import FourTermBound.DVCZCut

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DB
open CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : CZ.Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ}

open ShiftRoth.Pair.Optimize.Levels

variable {g : G → ℝ}
def signed (f g : G → ℝ) (β : ℝ) (z : G) := f z-β*g z

omit [Fintype G] in
lemma weaker (h : Child V (signed f g β') 0 E) (hb : β' ≤ β) (hg : ∀ x, 0 ≤ g x) :
    Child V (signed f g β) 0 E := by
  intro A ha C hc z
  apply le_trans _ (h A ha C hc z)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right hb (hg _)) _) le_rfl

lemma adjust (ha : Covers P A V) (hp : P.Nonempty) (hv : V.Nonempty)
    (h : Stable μ V q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β') (hβ' : q^2 * β' ≤ β) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hb : 0 < b) (C : Finset G) :
    joint μ A C b (fun x => f x-β*g x) ≤
    q*(size P/b) * returned μ P V A C (fun x => f x-β'*g x) := by
  have hm (x) (hx : x ∈ V) (y) (hy : y ∈ V) :
      CZ.total A C (fun z => μ.prob z*(f z-β*g z)) ≤
      q*CZ.total A C (fun z => μ.prob (z-(x+y))*(f z-β'*g z)) := by
    simp only [CZ.total,mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun c _ =>
      h.upper (β:=β*g (a+c)) hq (mul_nonneg hβ (hg (a+c)))
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hβ' (hg _)) hf hx hy (a+c)
  have hg := sum_le_sum fun x hx => sum_le_sum (hm x hx)
  simp only [sum_size_mul,← mul_sum] at hg
  rw [joint_eq,returned_eq ha]
  have hs := size_pos.mpr hp
  have hs' := size_pos.mpr hv
  field_simp
  linarith only [hg]


lemma adjusted (hs : Child V (signed f g β') 0 E) (he : 0 ≤ E)
    (ha : Covers P A V) (hp : P.Nonempty) (hv : V.Nonempty)
    (h : Stable μ V q) (hq : 0 ≤ q)
    (hβ : 0 ≤ β') (hβ' : q^2 * β' ≤ β) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hb : 0 < b) (hc : ReturnedCost P V A C b w) (z : G) :
    joint μ A C b (test (signed f g β) 0 z) ≤ q*(size P/b) * (E * (w * weight A C b)) := by
  have hw (b : ℝ) : test (signed f g b) 0 z = fun x => f (z+x)-b*g (z+x) := by
    ext x; simp [test,signed]
  rw [hw]
  apply (adjust ha hp hv h hq hβ hβ' (f:=fun x => f (z+x)) (g:=fun x => g (z+x))
    (fun x => hf _) (fun x => hg _) hb C).trans
  rw [← hw β']
  exact mul_le_mul_of_nonneg_left (returned_pot hc μ he (F:=test (signed f g β') 0 z)
    (fun x s => hs.pieces A C z s x (s-x))) (mul_nonneg hq (div_nonneg (size_nonneg _) hb.le))
end DB
end FourTerm
