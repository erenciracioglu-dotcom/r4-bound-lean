module

public import FourTermBound.DVCoeffRow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

lemma profile (hB : 100 ≤ B p) (hb : B p ≤ b) (m : Mono n) :
    Offset.Profile (b^6) (R.center m) (R.half m) := by
  have h1 : 0 ≤ b^6 := by positivity
  have he : exp (-B p) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hB])
  have hl : 4 ≤ exp (b^6)*exp (-B p) := by
    have hh := power_step (hB.trans hb) (by decide : 1 < 6)
    rw [pow_one] at hh
    rw [← exp_add]
    linarith only [add_one_le_exp (b^6 + - B p),hh,hB,hb]
  by_cases hm : m=mon none none
  · subst m
    rw [center,ite_eq_right R.at_root,half,ite_eq_left rfl]
    exact ⟨h1,exp_pos _,by rw [abs_zero];linarith only [he],by linarith only [hl]⟩
  rw [center,half,ite_eq_right hm]
  split
  · exact ⟨h1,by positivity,by rw [abs_of_pos (exp_pos _)]; linarith only [he],
      by linarith only [hl]⟩
  exact ⟨h1,one_pos,by norm_num,by simpa using one_le_exp h1⟩

lemma sample (hB : 100 ≤ B p) (hb : B p ≤ b)
    (hd : ∀ m, 2*exp (b^6) ≤ R.unit Y m) (m : Mono n) :
    Sample (R.unit Y m) (2*b^6+3) (R.atoms Y m) :=
  (R.profile hB hb m).scalar (hd m)

lemma shape {ι : Type} (hB : 100 ≤ B p) (hb : B p ≤ b) (g : ι → Mono n) :
    Shape (R.realBump ∘ g) (2*b^6+3) :=
  Offset.shape (fun i => R.profile hB hb (g i))

lemma normalized {ι : Type} (hB : 100 ≤ B p) (g : ι → Mono n) :
    Normalized (R.realBump ∘ g) :=
  Offset.total (fun i => R.profile hB le_rfl (g i))

lemma amount_bound (hB : 100 ≤ B p) (m : Mono n) :
    sigma p ≤ R.amount m ∧ R.amount m ≤ 1 := by
  have hu : sigma p ≤ 1 := exp_le_one_iff.mpr (by linarith only [(E_size hB).1,hB])
  rw [amount]
  split
  · exact ⟨hu,le_rfl⟩
  exact ⟨le_rfl,hu⟩

lemma amount_pos (m : Mono n) : 0 < R.amount m := by
  unfold amount
  split
  · exact one_pos
  exact exp_pos _

end CoeffRow
end DN
end FourTerm
