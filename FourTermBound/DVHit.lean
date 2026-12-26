module

public import FourTermBound.DVCubeAvg

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {n g M : ℕ}

lemma hit_base {x b z : Pt n} (hd : g ∣ M) (h : Matches M (x+times g z) b) :
    Matches g x b :=
  (by simpa using ((Matches.same g x).add (times_zero g z)).symm :
    Matches g x (x+times g z)).trans (h.mod hd)

lemma hit_iff (hg : 0 < g) (hd : g ∣ M) (x z t : Pt n) :
    Matches M (x + times g z) (x + times g t) ↔ Matches (M/g) z t := by
  calc
    _ ↔ Matches M (times g z) (times g t) := by
      rw [add_comm x,add_comm x]
      exact ⟨fun h => h.cancel,fun h => h.add (Matches.same _ _)⟩
    _ ↔ _ := by
      have h := times_iff (x:=z) (y:=t) (q:=M/g) hg
      rwa [Nat.mul_div_cancel' hd] at h

lemma normalized_hit (hg : 0 < g) (hM : 0 < M) (hd : g ∣ M)
    (x b : Pt n) (c : ℝ) :
    (M:ℝ)^n * avg (cube n M) (fun z => if Matches M (x+times g z) b then c else 0) =
    if Matches g x b then (g:ℝ)^n*c else 0 := by
  by_cases he : Matches g x b
  · rw [ite_eq_left he]
    obtain ⟨t,rfl⟩ := match_point he.symm
    simp only [hit_iff hg hd]
    have hp : 0 < M/g := Nat.div_pos (Nat.le_of_dvd hM hd) hg
    have hf : Cyclic (M/g) (fun z => if Matches (M/g) z t then c else 0) := by
      intro y z hy
      dsimp only
      rw [hy.iff (Matches.same _ t)]
    rw [lift_avg hp hM (Nat.div_dvd_of_dvd hd) hf,match_avg hp]
    have hu : ((M/g:ℕ):ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hv : (M:ℝ) = g*(↑(M/g):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    rw [hv,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hu)]
  rw [ite_eq_right he]
  have hn (z : Pt n) : ¬ Matches M (x+times g z) b := fun h => he (hit_base hd h)
  simp only [hn,ite_false,avg.const (cube_nonempty n hM),mul_zero]

theorem hit (hg : 0 < g) (hM : 0 < M) (hd : g ∣ M) (x b : Pt n)
    (c : ℝ) (F : Pt n → ℝ) (h : ∀ z, Matches M (x+times g z) b → F z = c) :
    (M:ℝ)^n * avg (cube n M) (fun z => if Matches M (x+times g z) b then F z else 0) =
    if Matches g x b then (g:ℝ)^n*c else 0 := by
  apply Eq.trans _ (normalized_hit hg hM hd x b c)
  congr 1
  apply avg.congr
  intro z _
  split
  · exact h z (by assumption)
  · rfl

end DQ
end FourTerm
