module

public import FourTermBound.DVHuberInsert
public import FourTermBound.DVHuberStep

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Huber
variable {R x y z : ℝ}

variable {α ι : Type} {s : Finset α} {f g : α → ℝ} {δ : ℝ} {n : ℕ}

def normalized (R : ℝ) (f : α → ℝ) := fun x => clip R (f x)/R

lemma valid (hr : 1 ≤ R) (f : α → ℝ) (x : α) : |normalized R f x| ≤ 1 := by
  have hp : 0 < R := by linarith only [hr]
  rw [normalized,abs_div,abs_of_pos hp,div_le_one hp]
  exact cap hp.le _

def residual (f : α → ℝ) (Y : Finset ι) (w : ι → ℝ) (v : ι → α → ℝ) :=
  fun x => f x - expand Y w v x

theorem learn (s : Finset α) (hs : s.Nonempty) (v : ι → α → ℝ)
    (allowed : ι → Prop) (ok : (α → ℝ) → Prop)
    (hr : 1 ≤ R) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hv : ∀ i, allowed i → ∀ x ∈ s, |v i x| ≤ 1)
    (hi : ∀ g, (∀ x, |g x| ≤ 1) → ¬ ok g →
      ∃ i, allowed i ∧ δ ≤ |avg s (fun x => g x * v i x)|)
    (hn : energy s R f < (n:ℝ) * δ^2) :
    ∃ (Y : Finset ι) (w : ι → ℝ), Y.card ≤ n ∧
      (∀ i ∈ Y, allowed i ∧ |w i| ≤ (n:ℝ)) ∧
      ok (normalized R (residual f Y w v)) ∧ energy s R (residual f Y w v) ≤ energy s R f := by
  have hp : 0 ≤ R := zero_le_one.trans hr
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact False.elim ((nonneg hp s f).not_gt hn)
  | succ n ih =>
    by_cases h : ok (normalized R f)
    · refine ⟨∅,0,by simp,by simp,?_⟩
      rw [show residual f ∅ (0 : ι → ℝ) v = f by ext; simp [residual,expand]]
      exact ⟨h,le_rfl⟩
    obtain ⟨i,hi,hc⟩ := hi _ (valid hr f) h
    obtain ⟨a,ha,he⟩ := descend (f:=f) hs hr hd (hv i hi) hc
    rw [Nat.cast_succ] at hn
    have hlt : energy s R (fun x => f x-a*v i x) < (n:ℝ)*δ^2 := by
      linarith only [hn,he]
    obtain ⟨Y,w,hy,hw,ho,hl⟩ := ih hlt
    obtain ⟨u,hu',hu''⟩ := insert_term (i:=i) (Y:=Y)
      (fun j hj => (hw j hj).2) (ha.le.trans hu) v
    have hh : residual f (insert i Y) u v = residual (fun x => f x-a*v i x) Y w v := by
      ext x
      simp only [residual,hu'']
      ring
    refine ⟨insert i Y,u,(card_insert_le _ _).trans (Nat.succ_le_succ hy),?_,?_⟩
    · intro j hj
      rw [Nat.cast_succ]
      exact ⟨(mem_insert.mp hj).elim (fun h => h.symm ▸ hi) (fun he => (hw _ he).1),hu' j hj⟩
    rw [hh]
    exact ⟨ho,hl.trans (he.trans (sub_le_self _ (sq_nonneg _)))⟩

end DG.Huber
end FourTerm
