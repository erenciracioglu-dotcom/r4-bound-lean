module

public import FourTermBound.DVSwapDraw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
open Function
variable {ι σ : Type} [DecidableEq ι] (i : ι)

variable [Fintype ι] [Fintype σ] [Nonempty σ]

theorem uniform_update (g : (ι → σ) → ℝ) :
    avg univ g = avg univ (fun z => avg univ (fun x => g (update z i x))) := by
  let S := (ι → σ) × σ
  let f (v : S) := g v.1
  have he : ∑ v, f v = ∑ v, f (exchange i v) :=
    (sum_nbij' (exchange i) (exchange i) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun v _ => exchange_twice i v)
      (fun v _ => exchange_twice i v) (fun _ _ => rfl) :
        ∑ v, f (exchange i v) = ∑ v, f v).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hs : (fun z => g z) = (fun z => avg (univ : Finset σ) (fun _ => g z)) :=
    funext fun z => (avg.const univ_nonempty _).symm
  calc
    _ = avg univ (fun z => avg (univ : Finset σ) (fun _ => g z)) := congrArg (avg _) hs
    _ = _ := by
      unfold avg
      simp only [div_eq_mul_inv,← sum_mul]
      rw [show (∑ z, ∑ _x : σ, g z) = ∑ z, ∑ x : σ, g (update z i x) from he]

end Rule
end FourTerm
