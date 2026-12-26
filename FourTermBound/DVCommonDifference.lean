module

public import FourTermBound.DVCommonShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

variable {P : Pivots a k} {i : Fin a} {K : Pair d} {u c : Pt k} {ν : Vec a}

def Pair.move (K : Pair d) (R : Blocks n a l) (i : Fin a) := K.h • axis (R.r i)

lemma Pair.displacement (K : Pair d) (R : Blocks n a l) (i : Fin a) :
    K.stop R i = K.start R i + K.move R i := by
  rw [stop,start,move,add_smul,natCast_zsmul]

lemma diff_eq (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (K : Pair d) (u : Pt k) (ν : Vec a) (i : Fin a) (x : Pt n) :
    difference R U F g K u ν i x =
    rowValue u (orbitStep F (U.reindex g) (K.stop R i) K.last x -
      orbitStep F (U.reindex g) (K.start R i) K.first x) + U.step*K.h*ν i := by
  rw [difference,Pair.stop,Pair.start,phase_r,phase_r,char_sub]
  push_cast
  ring

lemma difference_affine (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (K : Pair d) (u : Pt k) (ν : Vec a) (i : Fin a) :
    Affine (fun x => difference R U F g K u ν i (x-K.start R i)) := by
  have hd : Affine (difference R U F g K u ν i) :=
    (phase_affine _ _ _ _ _ _ _ _).sub (phase_affine _ _ _ _ _ _ _ _)
  apply hd.substitute (φ:=fun x => x-K.start R i)
  intro j
  simp only [Pi.sub_apply,Int.cast_sub]
  exact (Affine.coord j).sub (Affine.const _)

lemma Pivots.relation.diff (hc : P.relation u c)
    (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (K : Pair d) (ν : Vec a) (i : Fin a) (x : Pt n) :
    (P.D:ℝ) * (difference R U F g K u ν i x - U.step*K.h*delta P u ν i) =
    rowValue c (fun j => difference R U F g K (P.row j) (P.ν j) i x) := by
  simp_rw [diff_eq]
  rw [hc.project,delta]
  ring

lemma Common.adjusted (hk : Common R U F g P b i K) (hp : Spans R U F g b (b^12) P)
    (h : Input C b R U F N) (hb : 100 ≤ b) (ho : Observed R U F g b (b^12) u ν)
    {x : Pt n} (hx : twice U.box x) :
    |residual (P.D*(difference R U F g K u ν i x - U.step*K.h*delta P u ν i))| ≤
      exp (-(8*b^24)) := by
  obtain ⟨c,hc,he⟩ := hp.covers u ν ho
  rw [he.diff]
  have ha := angle_sum (x:=fun j => difference R U F g K (P.row j) (P.ν j) i x) hc
    (exp_pos _).le zero_le_one (fun j => by rw [one_mul]; exact hk.controls j x hx)
  rw [one_mul] at ha
  have hu : 1 ≤ b := by linarith only [hb]
  have h₁ := exp_monotone (pow_le_pow_right₀ hu (by decide : 12 ≤ 24))
  have h₂ : (k:ℝ) ≤ exp (b^24) := by
    linarith only [add_one_le_exp (b^24),h.data.central,le_self_pow₀ hu (by decide : (24:ℕ) ≠ 0)]
  apply ha.trans
  apply le_trans (b:=exp (b^24)*(exp (b^24)*exp (-(10*b^24)))) (by gcongr)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only

lemma Common.motion (hk : Common R U F g P b i K)
    (h : Input C b R U F N) (hb : 100 ≤ b) {T : Vec d → ℂ} (ht : Mode F b u T)
    (ν : Vec a) (x : Pt n) :
    ‖testWave R U g u T ν (x+K.move R i) - testWave R U g u T ν x *
      wave (difference R U F g K u ν i (x-K.start R i))‖ ≤ 2*exp (-(10*b^24)) := by
  let y := x-K.start R i
  have hy : y+K.start R i = x := sub_add_cancel _ _
  have hz : y+K.stop R i = x+K.move R i := by rw [Pair.displacement,← add_assoc,hy]
  let L := difference R U F g K u ν i y
  let s := phase R U g F u ν (K.start R i) K.first y
  let t := phase R U g F u ν (K.stop R i) K.last y
  let f := testWave R U g u T ν
  have hu : 1 ≤ b := by linarith only [hb]
  have hw := le_self_pow₀ hu (by decide : (24:ℕ) ≠ 0)
  have he : tiny (b^24) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hw,hb])
  have hc := Data_cost h.data (hb.trans hw) hw (pow_le_pow_right₀ hu (by decide))
  have h₁ := (ht.phase (R:=R) h.data (exp_pos _).le he hk.start ν y).trans hc
  have h₂ := (ht.phase (R:=R) h.data (exp_pos _).le he hk.stop ν y).trans hc
  rw [hy] at h₁
  rw [hz] at h₂
  rw [two_mul (exp _)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f y * wave t) _).trans
  refine add_le_add h₂ ?_
  have hL : f y*wave t = f y*wave s*wave L := by
    rw [mul_assoc,← wave.add,show s+L = t from add_sub_cancel _ _]
  rw [hL]
  change ‖f y * wave s * wave L - f x * wave L‖ ≤ _
  rw [← sub_mul,norm_mul,wave.norm,mul_one,norm_sub_rev]
  exact h₁

end DJ
end FourTerm
