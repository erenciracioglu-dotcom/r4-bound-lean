module

public import FourTermBound.DVCentralProjection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable (F : Test d k) (H : AddSubgroup (Vec k))


lemma integral {x : Vec d} (z : Vec k) (q : Pt k) :
    F.F x (z+asReal q) = F.F x z := by
  simpa only [asReal_zero,Law.cross_zero,add_zero] using F.invariant x z 0 q

variable {F}

lemma shifted_bound (hf : Data F b) {x y : Vec d} {z w : Vec k}
    (hx : Bounded x 10) (hy : Bounded y 10)
    (hr : 0 ≤ r) (hu : Bounded (x-y) r) (hv : Bounded (z-w) r) (v : Vec k) :
    |F.F x (z+v) - F.F y (w+v)| ≤ exp b * r := by
  by_cases ht : r ≤ 1
  · obtain ⟨q,hq⟩ := floor_reduce (z+v)
    have hk : Bounded ((z+v+asReal q)-(w+v+asReal q)) r := by
      rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      exact hv
    rw [← integral F (x:=x) (z+v) q,← integral F (x:=y) (w+v) q]
    exact hf.lip _ _ _ _ _ hr hx hy (fun i => (hq i).trans (by norm_num)) (hq.same hk ht) hu hk
  apply le_trans _ (one_le_mul_of_one_le_of_one_le (one_le_exp
    (by linarith only [hf.large] : 0 ≤ b)) (le_of_not_ge ht))
  rw [abs_le]
  constructor <;> linarith only [F.cap x (z+v),F.cap y (w+v)]

theorem data (hf : Data F b) : Data (projected F H) b := by
  refine ⟨hf.large,hf.horiz,hf.central,hf.coeff,?_⟩
  intro x y z w r hr hx hy _ _ hu hv
  have h : ∀ v : H, |shifted F H x z v - shifted F H y w v| ≤ exp b*r :=
    fun v => shifted_bound hf hx hy hr hu hv v
  have hb : Shifts.bounded (fun v => shifted F H x z v - shifted F H y w v) :=
    ⟨_,h⟩
  change |Shifts.mean (shifted F H x z) - Shifts.mean (shifted F H y w)| ≤ _
  rw [← Shifts.sub (bounded_shift _ _ _ _) (bounded_shift _ _ _ _),abs_le]
  exact ⟨lower hb fun v => (abs_le.mp (h v)).1,upper hb fun v => (abs_le.mp (h v)).2⟩

end Signal
end FourTerm
