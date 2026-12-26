module

public import FourTermBound.DVLocalTail

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {α : Type} {x : ℝ} {p e a r : ℕ}

def floorCharge (x : ℝ) (p a : ℕ) :=
  if (p:ℝ) ≤ x^120 then (x^120)^(a+1) else 1

def event (H : α → ℕ) (b : ℕ) (t : α) := indicator (b ≤ H t)

def charge (x : ℝ) (p a : ℕ) (H : α → ℕ) (b : ℕ) (t : α) :=
  if x^120 ≤ (p:ℝ)^b then ((p:ℝ)^b)^(a+1) * event H b t else 0

lemma event_pos (H : α → ℕ) (b : ℕ) (t : α) : 0 ≤ event H b t := by
  unfold event indicator
  split <;> norm_num

lemma charge_pos (x : ℝ) (p a : ℕ) (H : α → ℕ) (b : ℕ) (t : α) :
    0 ≤ charge x p a H b t := by
  unfold charge
  split
  · exact mul_nonneg (by positivity) (event_pos _ _ _)
  · exact le_rfl

lemma floor_one (hx : 100 ≤ x) : 1 ≤ floorCharge x p a := by
  rw [floorCharge]
  split
  · exact one_le_pow₀ (one_le_pow₀ (by linarith only [hx]))
  · exact le_rfl

lemma pay_height (hx : 100 ≤ x) (hp : p.Prime) (a : ℕ)
    {H : α → ℕ} {t : α} (h : H t ≤ e) :
    ((p:ℝ)^(H t))^(a+1) ≤ floorCharge x p a + ∑ b ∈ range e, charge x p a H (b+1) t := by
  have hu : 0 ≤ ∑ b ∈ range e, charge x p a H (b+1) t :=
    sum_nonneg fun _ _ => charge_pos _ _ _ _ _ _
  cases he : H t with
  | zero =>
    rw [pow_zero,one_pow]
    exact (floor_one hx).trans (le_add_of_nonneg_right hu)
  | succ b =>
    by_cases hl : x^120 ≤ (p:ℝ)^(b+1)
    · apply le_add_of_nonneg_of_le (zero_le_one.trans (floor_one hx))
      have hm : b ∈ range e := mem_range.mpr (by omega)
      have hh := single_le_sum (f:=fun b => charge x p a H (b+1) t)
        (fun i _ => charge_pos _ _ _ _ _ _) hm
      apply le_trans _ hh
      simp [charge,hl,event,indicator,he]
    have ht : (p:ℝ) ≤ x^120 := (le_self_pow₀ (by exact_mod_cast hp.pos : (1:ℝ) ≤ p)
      (Nat.succ_ne_zero b)).trans (le_of_not_ge hl)
    apply le_add_of_le_of_nonneg _ hu
    rw [floorCharge,ite_eq_left ht]
    exact pow_le_pow_left₀ (by positivity) (le_of_not_ge hl) _

/-- The exceptional probabilities in CY (2), with powers cleared. -/
def Tail (s : Finset α) (p a r : ℕ) (H : α → ℕ) :=
  ∀ b : ℕ, 0 < b → ((p:ℝ)^b)^(2*quarter r) * avg s (event H b) ≤
    (Sstar a r:ℝ)^(2*Dprime r)

theorem local_average {s : Finset α} {H : α → ℕ} (hs : s.Nonempty)
    (hx : 100 ≤ x) (hp : p.Prime) (ha : 0 < a) (hr : a ≤ r) (hr' : (r:ℝ) ≤ x^3)
    (ht : Tail s p a r H) {e : ℕ} (he : ∀ t ∈ s, H t ≤ e) :
    avg s (fun t => ((p:ℝ)^(H t))^(a+1)) ≤ floorCharge x p a + 2/(p:ℝ)^2 := by
  apply (avg.mono (fun t h => pay_height hx hp a (he t h))).trans
  rw [avg.add,avg.const hs,← avg.commute_sum (range e) s (fun b t => charge x p a H (b+1) t)]
  apply add_le_add le_rfl
  apply le_trans _ (geometric hp e)
  apply sum_le_sum
  intro b _
  unfold charge
  rw [avg.split]
  split
  · next h =>
    rw [avg.mul]
    exact tail_charge (avg.nonneg fun _ _ => event_pos _ _ _)
      (one_le_pow₀ (by exact_mod_cast hp.pos : (1:ℝ) ≤ p)) ha hr
      ((star_limit hx hr hr').trans h) (ht _ (Nat.succ_pos _))
  · rw [avg.const hs]
    positivity

end DQ
end FourTerm
