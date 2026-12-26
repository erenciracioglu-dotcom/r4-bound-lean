module

public import FourTermBound.DVTwists
public import FourTermBound.DVScalarExtension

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

open DT

variable {A : Chart p w U}

namespace LiftLaw
variable {q : ℕ} {r : ℝ} {τ : Pt I.n → ℂ}

abbrev Space (n d : ℕ) := Vec n × Vec d
def junction (A : Chart p w U) (x : Pt I.n) : Space I.n d :=
  (normalized I x,normalizedError A x)

structure Reader (n d q : ℕ) (r : ℝ) where
  value : Pt n → Pt d → Space n d → ℝ
  cap : ∀ x k y, |value x k y| ≤ 1
  periodic : ∀ x x' k k', Matches q x x' → Matches q k k' → value x k = value x' k'
  lip : ∀ x k y y', |value x k y - value x k y'| ≤ exp r * dist y y'

namespace Reader
variable (V : Reader n d q r)

lemma cont (x : Pt n) (k : Pt d) : Continuous (V.value x k) := by
  have h : LipschitzWith ⟨exp r,(exp_pos _).le⟩ (V.value x k) :=
    LipschitzWith.of_dist_le_mul fun y y' => by rw [Real.dist_eq]; exact V.lip x k y y'
  exact h.continuous

lemma dist_iff {y y' : Space n d} {a : ℝ} (ha : 0 ≤ a) :
    dist y y' ≤ a ↔
    (∀ i, |y.1 i-y'.1 i| ≤ a) ∧ (∀ i, |y.2 i-y'.2 i| ≤ a) := by
  rw [dist_eq_norm,Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg ha,
    pi_norm_le_iff_of_nonneg ha]
  simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs]

lemma close (x : Pt n) (k : Pt d) {y y' : Space n d} {a : ℝ} (ha : 0 ≤ a)
    (hy : ∀ i, |y.1 i-y'.1 i| ≤ a) (hz : ∀ i, |y.2 i-y'.2 i| ≤ a) :
    |V.value x k y - V.value x k y'| ≤ exp r * a :=
  (V.lip x k y y').trans (mul_le_mul_of_nonneg_left ((dist_iff ha).mpr ⟨hy,hz⟩)
    (exp_pos _).le)

def Realizes (V : Reader I.n d q r) (A : Chart p w U) (g : Pt I.n → ℝ) :=
  ∀ x ∈ I.sites, V.value x (height A x) (junction A x) = g x

end Reader

lemma same_residue {x x' : Pt n} (he : Matches q x x') (i : Fin n) :
    (x i:ZMod q) = x' i := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (x i - x' i) q |>.mpr (he i)
  rwa [Int.cast_sub,sub_eq_zero] at h

end LiftLaw
end DN
end FourTerm
