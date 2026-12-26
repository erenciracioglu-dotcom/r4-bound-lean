module

public import FourTermBound.DVClipStep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop} {n k : ℕ}

def sumAt (θ : ℝ) (g : Fin n → α → ℝ) (x : α) := ∑ i, θ * g i x

lemma cons_sum (a : α → ℝ) (g : Fin n → α → ℝ) (x : α) :
    sumAt θ (Fin.cons a g) x = θ*a x + sumAt θ g x := by
  simp [sumAt,Fin.sum_univ_succ]

lemma sum_le (ht : 0 ≤ θ) (g : Fin n → α → ℝ) {x : α}
    (hg : ∀ i, |g i x| ≤ 1) : |sumAt θ g x| ≤ n*θ := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, θ := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hg i) ht).trans_eq (mul_one _)
    _ = _ := by simp

theorem iterate (hs : s.Nonempty) (hm : 0 ≤ M) (ht : 0 ≤ θ)
    (hd : Detects s M θ Atom Good) (hb : risk s M f < k*θ^2) :
    ∃ (n : ℕ) (g : Fin n → α → ℝ), n < k ∧
      (∀ i, Atom (g i) ∧ ∀ x ∈ s, |g i x| ≤ 1) ∧
      Good (fun x => clip M (f x - sumAt θ g x)) ∧
      risk s M (fun x => f x - sumAt θ g x) ≤ risk s M f := by
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hb
    exact (hb.not_ge (avg.nonneg fun _ _ => loss_nonneg hm _)).elim
  | succ k ih =>
    by_cases hg : Good (fun x => clip M (f x))
    · refine ⟨0,Fin.elim0,by omega,fun i => i.elim0,?_,?_⟩
      · simpa [sumAt] using hg
      · simp [sumAt]
    obtain ⟨a,ha,hab,hc⟩ := hd _ (fun _ _ => clip_bound hm _) hg
    have he := step hs hm ht hab hc
    rw [Nat.cast_succ] at hb
    obtain ⟨n,g,hn,hg',hgood,hr⟩ := ih (f:=fun x => f x - θ*a x)
      (by linarith only [he,hb])
    refine ⟨n+1,Fin.cons a g,by omega,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro ha hab
      | succ j => simpa using hg' j
    · simpa only [cons_sum,← sub_sub] using hgood
    · simp only [cons_sum,← sub_sub]
      exact hr.trans (he.trans (sub_le_self _ (sq_nonneg _)))

end DP
end FourTerm
