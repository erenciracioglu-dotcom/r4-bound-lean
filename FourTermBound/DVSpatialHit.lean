module

public import FourTermBound.DVSpatialLinear
public import FourTermBound.DVHit

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ.Inverse
variable {j s n a d k : ℕ} {D : System j s n a d k} (W : Inverse D)

lemma shifted (r : Pt D.m) (z : Pt j) (u : Pt s) (v : Pt n) :
    Matches D.M (D.site (r + linear W.T (times D.h z)) u v)
      (D.site r u v + times D.h z) := by
  rw [System.site_add]
  exact (Matches.same _ _).add (W.solve _)

lemma on_target (r : Pt D.m) (i z : Pt j) (u : Pt s) (v : Pt n)
    (h : Matches D.M (D.site r u v + times D.h z) i) :
    Matches D.M (r + linear W.T (times D.h z)) (W.project i u v r) := by
  rw [match_add_iff] at h
  exact (Matches.same _ _).add (h.linear W.T)

lemma gate (t : Pt D.m) (i : Pt j) (u : Pt s) (v : Pt n) :
    Matches D.h (D.site (D.base + times D.h t) u v) i ↔
      Matches D.h i (D.site D.base u v) := by
  rw [System.site_add,times_linear]
  have hh := (Matches.same D.h (D.site D.base u v)).add (times_zero D.h (linear D.V t))
  rw [add_zero] at hh
  exact (hh.iff (Matches.same _ i)).trans ⟨Matches.symm,Matches.symm⟩

lemma one (i : Pt j) (u : Pt s) (v : Pt n) (t : Pt D.m) {f : Pt D.m → ℝ}
    (hf : Cyclic D.M f) :
    (D.M:ℝ)^j * avg (cube j D.M) (fun z =>
      let r := D.base + times D.h (t + linear W.T z)
      if Matches D.M (D.site r u v) i then f r else 0) =
    if Matches D.h i (D.site D.base u v) then
      (D.h:ℝ)^j * f (W.param i u v t) else 0 := by
  let r := D.base + times D.h t
  rw [← gate t]
  apply Eq.trans _ (hit D.step D.positive D.divides (D.site r u v) i (f (W.param i u v t))
    (fun z => f (r+linear W.T (times D.h z))) (fun z h => hf _ _ (W.on_target r i z u v h)))
  congr 1
  apply avg.congr
  intro z _
  dsimp only
  rw [times_add,← times_linear,← add_assoc]
  rw [(W.shifted r z u v).iff (Matches.same _ i)]

/-- Average the spatial restriction exactly without changing the other test. -/
theorem spatial (i : Pt j) (u : Pt s) (v : Pt n) {f : Pt D.m → ℝ}
    (hf : Cyclic D.M f) :
    (D.M:ℝ)^j * avg D.inputs.support (fun r =>
      if Matches D.M (D.site r u v) i then f r else 0) =
    if Matches D.h i (D.site D.base u v) then
      (D.h:ℝ)^j * avg (cube D.m D.M) (fun t => f (W.param i u v t)) else 0 := by
  let g (r : Pt D.m) := if Matches D.M (D.site r u v) i then f r else 0
  have hg : Cyclic D.M g := by
    intro x y h
    unfold g
    rw [(D.site_mod u v h).iff (Matches.same _ _),hf x y h]
  let F := fun t => g (D.base + times D.h t)
  have hF : Cyclic D.M F := cyclic_larger (D.input_cyclic hg) (Nat.div_dvd_of_dvd D.divides)
  have he : avg (cube D.m D.M) F = avg (cube j D.M) (fun z =>
      avg (cube D.m D.M) (fun t => F (t+linear W.T z))) := by
    simp_rw [shift_avg D.positive hF]
    exact (avg.const (cube_nonempty j D.positive) _).symm
  rw [D.inputs_avg hg,show (fun r => g (D.base + times D.h r)) = F from rfl,he,
    avg.commute,← avg.mul]
  apply Eq.trans (avg.congr (fun t _ => W.one i u v t hf))
  rw [avg.split,avg.mul,avg.const (cube_nonempty D.m D.positive)]

end DQ.Inverse
end FourTerm
