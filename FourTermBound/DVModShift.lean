module

public import FourTermBound.DVSection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k g M : ℕ}

lemma shifted_hit (hg : 0 < g) (hm : 0 < M) (hd : g ∣ M)
    {F : Pt d → Pt k → ℝ} (hf : TestMod M F) (p b : Pt a) (x : Pt d) (z : Pt k)
    (A : Fin k → Pt a) :
    (M:ℝ)^a * avg (cube a M) (fun y =>
      onFiber M b F (p+times g y) x (z+linear A (times g y))) =
      if Matches g p b then (g:ℝ)^a * F x (z + linear A (b-p)) else 0 := by
  apply hit hg hm hd p b _ (fun y => F x (z+linear A (times g y)))
  intro y hy
  rw [match_add_iff] at hy
  exact hf.2 _ _ _ _ (Matches.same _ _) ((Matches.same _ _).add (hy.linear A))

namespace Transport
variable {D : System j s n a d k} {W : Inverse D} {x : ℝ} (H : Transport W x)

def branch (t : Pt D.m) : Branch D :=
  ⟨H.g t,H.pos t,H.divides t,(W.lines t).choose,H.A⟩

lemma branch_sub (t : Pt D.m) (i : Pt j) (u : Pt s) (v : Pt n) :
    (H.branch t).sub i u v = W.param i u v t :=
  (W.lines t).choose_spec i u v

def localValue (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n)
    (F : Pt d → Pt k → ℝ) (t : Pt D.m) :=
  if Matches (H.g t) (W.out i u v t) b then
    (H.g t:ℝ)^a * F (W.first i u v t) (W.last i u v t+linear H.A (b-W.out i u v t))
  else 0

lemma branch_value (t : Pt D.m) (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n)
    (F : Pt d → Pt k → ℝ) :
    (H.branch t).reweight i b u v F =
      if Matches D.h i (D.site D.base u v) then (D.h:ℝ)^j * H.localValue i b u v F t
      else 0 := by
  simp only [Branch.reweight,Branch.agree,Branch.mass,Branch.adjusted,branch_sub]
  simp only [branch,localValue,Inverse.out,Inverse.first,Inverse.last]
  by_cases h : Matches D.h i (D.site D.base u v) <;>
    by_cases hb : Matches (H.g t) (D.output (W.param i u v t) u v) b <;>
    simp [h,hb,mul_assoc]

theorem average (i : Pt j) (b : Pt a) (u : Pt s) (v : Pt n)
    {F : Pt d → Pt k → ℝ} (hf : TestMod D.M F) :
    (D.M:ℝ)^a * avg (cube D.m D.M) (fun t =>
      onFiber D.M b F (W.out i u v t) (W.first i u v t) (W.last i u v t)) =
      avg (cube D.m D.M) (H.localValue i b u v F) := by
  let f (t : Pt D.m) (y : Pt a) := onFiber D.M b F
    (W.out i u v t + times (H.g t) y) (W.first i u v t)
    (W.last i u v t + linear H.A (times (H.g t) y))
  have he : avg (cube D.m D.M) (fun t =>
      onFiber D.M b F (W.out i u v t) (W.first i u v t) (W.last i u v t)) =
      avg (cube a D.M) (fun y => avg (cube D.m D.M) (fun t => f t y)) := by
    apply Eq.trans (avg.const (cube_nonempty a D.positive) _).symm
    exact avg.congr fun y _ => H.shift i u v y _ (onFiber_inv b hf)
  rw [he,← avg.commute _ _ f,← avg.mul]
  exact avg.congr fun t _ => shifted_hit (H.pos t) D.positive (H.divides t) hf _ _ _ _ _

end Transport
end DQ
end FourTerm
