module

public import FourTermBound.DVReturnScales
public import FourTermBound.DVDetect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid Fourier
variable {I J : Box} {d C : ℕ} {B : ℝ} {S T : Frame d} {U : Fiber I d}
    {y : Pt I.n} {b v : Pt d} {q : ℤ}

lemma detect_row (hs : Supported S U (B^3))
    (h : avg I.sites (fun x => (character b (value U.C x)).re) < -exp (-(B^3))) :
    (∃ z, S.space.mem z ∧ rowValue b z ≠ 0) ∧
    exp (-(B^3)) ≤ bias I (combine U.C b) := by
  constructor
  · by_contra! he
    have hz : ∀ x, character b (value U.C x) = 1 := fun x => by
      rw [character,he _ (hs.inside x),wave.zero]
    simp only [hz,Complex.one_re,avg.const I.present] at h
    linarith only [h,exp_pos (-(B^3))]
  · let z := cavg I.sites (fun x => character b (value U.C x))
    have hl : z.re < -exp (-(B^3)) := by unfold z; rw [cavg.re]; exact h
    have he : bias I (combine U.C b) = ‖z‖ := by
      simp only [bias,z,character,combine_eval,value,rowValue]
    rw [he]
    linarith only [hl,neg_le_abs z.re,Complex.abs_re_le_norm z]

lemma through_projection (h : Reduction S T b v q (B^3)) (hU : Supported S U (B^3))
    (hy : value U.C y = 0) (j : Cut J I) (hj : j.atPt 0 = y)
    (hb : 100 ≤ B) (hn : (I.n:ℝ) ≤ B)
    (hclose : ∀ x ∈ J.sites, ∃ z : ℤ,
      |((combine U.C b).eval (j.atPt x)-(combine U.C b).eval y)/q-z| ≤
        phError I.n (exp (B^7)) (phaseTol B)) :
    ∃ V : Fiber J d, Supported T V (B^3) ∧ value V.C 0 = 0 ∧
      ∀ x ∈ J.sites, bounds (value U.C (j.atPt x)) (value V.C x) (exp (-(B^2))) := by
  obtain ⟨A,ha⟩ := project_quad U.C j v q b
  refine ⟨⟨T.space,A,0⟩,⟨rfl,h.good,fun x => by rw [ha]; exact h.maps _ (hU.inside _)⟩,?_,?_⟩
  · change value A 0 = 0
    rw [ha,hj,hy]
    funext i
    simp [project,rowValue]
  · intro x hx i
    obtain ⟨z,hz⟩ := mod_mul (hclose x hx) (h.bound i)
    have he : (combine U.C b).eval y = 0 := by
      rw [combine_eval]
      change rowValue b (value U.C y) = _
      rw [hy]
      simp [rowValue]
    rw [he,sub_zero,combine_eval] at hz
    change close (value U.C (j.atPt x) i) (value A x i) _
    rw [ha]
    refine ⟨z,le_trans ?_ (hz.trans (small_perturbation hb hn))⟩
    apply le_of_eq
    congr 1
    change _ - project v q b (value U.C (j.atPt x)) i - _ =
      (v i:ℝ) * (rowValue b (value U.C (j.atPt x)) / q) - _
    unfold project
    ring

theorem return_step (ord : Ordinary C) (hc : (C:ℝ) ≤ B) (hb : 100 ≤ B)
    (hn : (I.n:ℝ) ≤ B) (hd : (d:ℝ) ≤ B) (hs : Supported S U (B^3))
    (hi : I.Long (sideReq B S.free.card)) (hy : y ∈ I.sites) (hz : value U.C y = 0)
    (hb' : smallRow b (exp (B^3)))
    (ha : avg I.sites (fun x => (character b (value U.C x)).re) < -exp (-(B^3))) :
    ∃ (T : Frame d) (J : Box) (j : Cut J I) (V : Fiber J d),
      T.free.card+1 = S.free.card ∧ J.n = I.n ∧ I.volume-2*B^9 ≤ J.volume ∧
      J.Long (sideReq B T.free.card) ∧ Supported T V (B^3) ∧ value V.C 0 = 0 ∧
      ∀ x ∈ J.sites, bounds (value U.C (j.atPt x)) (value V.C x) (exp (-(B^2))) := by
  obtain ⟨he,hf⟩ := detect_row hs ha
  have hh := le_self_pow₀ (show 1 ≤ B by linarith only [hb]) (by decide : (3:ℕ) ≠ 0)
  obtain ⟨T,v,q,hq⟩ := reduce_row (by positivity) (hd.trans hh) hs.good hb' he
  have h₀ : I.Long (B^10) := fun i =>
    le_trans (le_add_of_nonneg_right (show 0 ≤ S.free.card*(2*B^8) by positivity)) (hi i)
  obtain ⟨p,A,hA,hl⟩ := ord B I _ hc hn h₀ hf
  have hg := Nat.mul_pos hA.pos (Int.natAbs_pos.mpr hq.nonzero)
  have hsize := size_stride hb hA.bound hq.height
  have hε : 0 ≤ Corner.fraction B := (exp_pos _).le
  let J := Corner.box I (p*q.natAbs) (Corner.fraction B)
  let j : Cut J I := Corner.cut hy hg hε (Corner.small hb)
  have hp := step_tol hb hn
  have hh' (x) (hx : x ∈ J.sites) : ∃ z : ℤ,
      |((combine U.C b).eval (j.atPt x)-(combine U.C b).eval y)/q-z| ≤
        phError I.n (exp (B^7)) (phaseTol B) := by
    have hr := Corner.congruent hy hg hε (Corner.small hb) x
    have hv := Corner.displacement hy hg hε (Corner.small hb) hx
    apply hA.mod_change (x:=j.atPt x) hq.nonzero (j.into _ hx) hy
      (fun i => (hv i).trans (mul_le_mul_of_nonneg_right hp.1 (Nat.cast_nonneg _))) hr
    obtain ⟨z,hz⟩ := hl.change hA.pos hq.nonzero hr hv
    exact ⟨z,hz.trans hp.2⟩
  obtain ⟨V,hV,hz',hV'⟩ := through_projection hq hs hz j (Corner.zero _ _ _ _) hb hn hh'
  refine ⟨T,J,j,V,hq.drop,rfl,Corner.volume hn hg hsize,?_,hV,hz',hV'⟩
  intro i
  have ht := hi i
  rw [sideReq,← hq.drop,Nat.cast_succ] at ht
  apply le_trans _ (Corner.log_size I hg hsize i)
  unfold sideReq
  linarith only [ht]

end DK
end FourTerm
