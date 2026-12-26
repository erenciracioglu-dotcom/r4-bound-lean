module

public import FourTermBound.DVMonomialMatrix
public import FourTermBound.DVCubeAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM DM.Cube Grid
variable {d n j : ℕ} {W : Kernel d}

lemma num_inj : Function.Injective (num (n:=n)) := by
  intro s t h
  cases s <;> cases t <;> simp_all [num,Fin.ext_iff]

lemma mon_sym (s t : Var n) : mon s t = mon t s := by
  by_cases he : num s = num t
  · rw [num_inj he]
  rcases lt_or_gt_of_ne he with h|h
  · exact Subtype.ext (by rw [mon,dite_eq_left h.le,mon,dite_eq_right h.not_ge])
  exact Subtype.ext (by rw [mon,dite_eq_right h.not_ge,mon,dite_eq_left h.le])

lemma mon_restore (m : Mono n) : mon m.val.1 m.val.2 = m := by
  exact Subtype.ext (by rw [mon,dite_eq_left m.property])

lemma mono_sum (F : Var n → Var n → ℝ) (hF : ∀ s t, F s t = F t s) :
    ∑ s, ∑ t, F s t =
      2 * ∑ m : Mono n,
        (if m.val.1 = m.val.2 then F m.val.1 m.val.2 / 2 else F m.val.1 m.val.2) := by
  let g := fun s t : Var n =>
    if num s ≤ num t then (if s=t then F s t / 2 else F s t) else 0
  have hs (s t) : F s t = g s t + g t s := by
    by_cases he : s=t
    · subst t; unfold g; simp
    have hne : num s ≠ num t := fun h => he (num_inj h)
    rcases lt_or_gt_of_ne hne with h|h
    · simp [g,h.le,h.not_ge,he]
    simp [g,h.le,h.not_ge,Ne.symm he,hF s t]
  have ht : ∑ s, ∑ t, F s t = 2 * ∑ s, ∑ t, g s t := by
    conv_lhs => enter [2,s,2,t]; rw [hs]
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun s t => g t s),two_mul]
  rw [ht,← Fintype.sum_prod_type' g]
  congr 1
  symm
  apply Fintype.sum_of_injective (fun m : Mono n => m.val) Subtype.val_injective
  · intro p hp
    exact ite_eq_right (fun h => hp ⟨⟨p,h⟩,rfl⟩)
  intro m
  exact (ite_eq_left m.property).symm

def ordinary (Y : Space W (Var n)) (m : Mono n) (k : Fin d) :=
  if m.val.1 = m.val.2 then Y.val m.val.1 m.val.2 k / 2 else Y.val m.val.1 m.val.2 k

def atMono (w : Var n → ℤ) (m : Mono n) : ℤ := w m.val.1 * w m.val.2

lemma read_ordinary (Y : Space W (Var n)) (w : Var n → ℤ) (k : Fin d) :
    readAt Y.val w k / 2 = ∑ m, (atMono w m:ℝ) * ordinary Y m k := by
  let F := fun s t => (w s:ℝ)*w t*Y.val s t k
  have h (s t) : F s t = F t s := by
    unfold F
    rw [symmetric Y s t,mul_comm (w s:ℝ)]
  rw [readAt,mono_sum _ h,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_congr rfl fun m _ => ?_
  simp only [atMono,Int.cast_mul,ordinary,F]
  split <;> ring

end Cubes.Count
end FourTerm
