module

public import FourTermBound.DVRationalAt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

def adjust (G : Law d 1) (E K A p : Vec d) :=
  correction G E K A 0 - G.cross (E+K+A) p 0

/-- The unbounded isotropic coordinate cancels against the chart reduction. -/
lemma cancel (h₁ : G.cross K M 0 = 0) (h₂ : G.cross f K 0 = 0)
    (h₃ : G.cross f M 0 = 0) :
    adjust G (E+e) (K+M+f) (A+N) (p+(M+N)) - adjust G E K A p =
      (G.cross (E+e) f 0 + G.cross (e+f) ((E+K+A-p)-E) 0) +
      (G.cross M (A+N) 0 + G.cross (M+N) A 0 - G.cross (M+N) p 0) := by
  simp only [adjust,correction,cross_sum,cross_sum',cross_diff',Pi.add_apply,Pi.sub_apply,
    h₁,h₂,h₃,cross_self,Pi.zero_apply]
  rw [Signal.cross_reverse G A M,Signal.cross_reverse G A N,Signal.cross_reverse G N M]
  simp only [Pi.neg_apply]
  abel

end DE
end FourTerm
