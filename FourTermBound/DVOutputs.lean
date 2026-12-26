module

public import FourTermBound.DVPlateau
public import FourTermBound.DVRestored

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
attribute [local irreducible] B T P

namespace DT
variable {p d m k : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

/-- Real outputs p and integer outputs b in DR and the omitted coordinates.
The projection on the real variables is given in normalized units. -/
structure Outputs (S : Setup p w U m k) where
  a : ℕ
  o : ℕ
  dims : a+o+S.a+S.h = d
  E : Fin a → Vec d
  H : Fin a → Pt d
  O : Fin o → Pt d
  e : Fin o → Vec d → ℝ
  N : Vec o
  norm : ∀ i, Lip (fun b => mat E b i) (exp (B p^10))
  small : ∀ i, 0 < N i ∧ N i ≤ exp (10*B p)
  loc : Coordinates I (chartPolys U (idCut I) S.b) O N e (chartWidth (B p) w)
  lip : ∀ i, Lip (e i) (exp (B p^10))

def radius (x : ℝ) := exp (-(x^80))

namespace Outputs
variable {S : Setup p w U m k} (O : Outputs S)

def real (i : Pt I.n) := mat O.E (S.localArg i)
def deck (i : Pt I.n) := linear O.H (S.beta i)
def omitted (i : Pt I.n) := linear O.O (S.beta i) = 0

def tentWeight (z : Vec O.a) (b : Vec d) := shape (radius (B p)) (mat O.E b - z)

def omitWeight := exactMask O.N O.e 0

lemma omitted_eq {i : Pt I.n} (hi : i ∈ I.sites) (ha : S.active i) :
    O.omitWeight (S.localArg i) = if O.omitted i then 1 else 0 := by
  apply (exactMask_value 0 (linear O.O (S.beta i)) (S.localArg i) (fun l => (O.small l).1)
    (O.loc i hi ha)).trans
  by_cases h : O.omitted i
  · unfold omitted at h
    simp [h,omitted]
  · unfold omitted at h
    simp [h,Ne.symm h,omitted]

lemma tent_cap (z : Vec O.a) (b : Vec d) :
    0 ≤ O.tentWeight z b ∧ O.tentWeight z b ≤ 1 := shape_range (exp_pos _) _

lemma omit_cap (b : Vec d) : 0 ≤ O.omitWeight b ∧ O.omitWeight b ≤ 1 :=
  exactMask_cap _ _ _ _

lemma tent_lip (z : Vec O.a) :
    Lip (O.tentWeight z) (O.a*(exp (B p^10)/radius (B p))) :=
  lip_shape z (exp_pos _) O.norm

lemma omit_lip : Lip O.omitWeight (O.o*(exp (10*B p) * exp (B p^10))) := by
  have h (i : Fin O.o) : Lip (fun b => O.N i * O.e i b) (exp (10*B p) * exp (B p^10)) := by
    intro u v r hr he
    rw [← mul_sub,abs_mul,abs_of_pos (O.small i).1,mul_assoc]
    exact mul_le_mul (O.small i).2 (O.lip i u v r hr he) (abs_nonneg _) (exp_pos _).le
  simpa only [div_one,omitWeight,exactMask] using kernel_lip (fun _ => 1) 0 zero_lt_one h

end Outputs
end DT
end FourTerm
