module

public import FourTermBound.DVLeftBound
public import FourTermBound.DVCXReadout

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


lemma mat_close {a : ℕ} {V r : ℝ} (A : Fin k → Vec a) (ha : ∀ i j, |A i j| ≤ V)
    {x y : Vec a} (z : Vec a) (hr : 0 ≤ r) (h : ∀ i, |x i-y i| ≤ r) :
    Bounded (mat A (x-z)-mat A (y-z)) (a*V*r) := by
  rw [← mat_sub,sub_sub_sub_cancel_right]
  intro i
  apply (abs_sum_le_sum_abs _ _).trans
  have hn (j : Fin a) : |A i j * (x-y) j| ≤ V*r := by
    rw [abs_mul,Pi.sub_apply]
    exact (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (ha i j) hr)
  apply (sum_le_sum fun j _ => hn j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

namespace RealSection
variable (R : RealSection O) (M : Modular O)

def leftAt (e : Fixed M) (z : Vec R.ℓ) := (R.left z e.2.1).point e.1 e.2.2.1

def rightAt (M : Modular O) (e : Fixed M) :=
  S.F.G.prod ((R.middle e.2.1).point e.1 e.2.2.1)
    (DQ.pair M.q (M.D.horiz e.2.2.2 e.2.1 e.2.2.1) (M.D.central e.2.2.2 e.2.1 e.2.2.1))

def sample (e : Fixed M) (z : Vec R.ℓ) (b : Vec k) :=
  R.test M e.1 e.2.1 e.2.2.1 e.2.2.2 z b

lemma sample_eq (e : Fixed M) (z : Vec R.ℓ) (b : Vec k) :
    R.sample M e z b = S.F.read (move (S.F.G.prod (R.leftAt M e z) (R.rightAt M e)) b) := by
  change S.F.read (S.F.G.prod (S.F.G.prod (move _ b) _) _) = _
  rw [Law.assoc,move_left]
  rfl

lemma sample_zero (e : Fixed M) (z : Vec R.ℓ) :
    R.sample M e z 0 = S.F.read (S.F.G.prod (R.leftAt M e z) (R.rightAt M e)) := by
  rw [sample_eq]
  simp [move]

lemma shifted_lip (e : Fixed M) (z : Vec R.ℓ) {V : ℝ} (hV : 0 ≤ V)
    (A : Fin k → Vec O.a) (ha : ∀ i j, |A i j| ≤ V) :
    Lip (fun y => R.sample M e z (mat A (y-R.out z))) (exp (B p) * (O.a*V)) := by
  intro x y r hr h
  dsimp only
  rw [sample_eq,sample_eq,Test.read,Test.read,move,move,mul_assoc]
  apply S.data.vertical _ _ _ _ (by positivity)
  intro j
  simp only [Pi.add_apply,add_sub_add_left_eq_sub]
  exact mat_close A ha (R.out z) hr h j

end RealSection
end DT
end FourTerm
