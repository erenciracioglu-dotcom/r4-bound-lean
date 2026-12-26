module

public import FourTermBound.DVDGSix
public import FourTermBound.DVDGBoxTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}


namespace Axes
variable (A B C : Axes m) (V : Progressions m)
  {P : DI.Sample.Path I.n m} {F : Padded I → ℂ} {δ L η : ℝ}

def simple (a : Pt m → ℂ) (L δ : ℝ) :=
  ∀ (x : Pt m) (u v w : Pair → Pt m),
    Derived (fun z y i => a (x + u z + v y + w i)) L δ

def loss (I : Box) (F : Padded I → ℂ) (P : DI.Sample.Path I.n m) :=
  avg V.box.sites fun x => cuboid (A.window V) (B.window V) (C.window V)
    (shift I V.step (A.gather P.1)) (shift I V.step (B.gather P.1)) (shift I V.step (C.gather P.1))
    F (pad I (site P (V.point (A.foot B C x))))

lemma loss_nn (I : Box) (F : Padded I → ℂ) (P : DI.Sample.Path I.n m) :
    0 ≤ A.loss B C V I F P :=
  avg.nonneg fun _ _ => cuboid_nonneg _ _ _ _ _ _ _ _

lemma point3 (x : Pt m) (z y i : Pair) :
    V.point (A.foot B C x + A.inc z + B.inc y + C.inc i) =
    V.point (A.foot B C x) + (V.step:ℤ) • A.inc z + (V.step:ℤ) • B.inc y +
      (V.step:ℤ) • C.inc i := by
  ext
  simp only [Progressions.point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
  ring

lemma site3 (I : Box) (P : DI.Sample.Path I.n m) (x : Pt m) (z y i : Pair) :
    pad I (site P (V.point (A.foot B C x + A.inc z + B.inc y + C.inc i))) =
    pad I (site P (V.point (A.foot B C x))) + shift I V.step (A.gather P.1) z +
      shift I V.step (B.gather P.1) y + shift I V.step (C.gather P.1) i := by
  rw [point3,site,map_add (motion P.1),map_add (motion P.1),map_add (motion P.1),
    A.mapped,B.mapped,C.mapped]
  simp only [site,map_add,shift,add_assoc]

lemma test3 (hab : A.Separate B) (hac : A.Separate C) (hbc : B.Separate C)
    (P : DI.Sample.Path I.n m) {a : Pt m → ℂ}
    (ha : simple a L δ) (hη : 0 < η) (hf : ∀ x, ‖F x‖ ≤ 1) :
    ‖cavg V.support (fun y => F (pad I (site P y)) * a y)‖^2 ≤
    fee δ L η (A.loss B C V I F P) := by
  rw [V.average,A.triple_average B C V hab hac hbc,loss,← fee_avg V.box.present]
  apply (second_c V.box.present _).trans
  apply avg.mono
  intro x _
  apply le_trans _ ((ha (V.point (A.foot B C x))
    (fun z => (V.step:ℤ) • A.inc z) (fun y => (V.step:ℤ) • B.inc y)
    (fun i => (V.step:ℤ) • C.inc i)).test (A.window_pos V) (B.window_pos V) (C.window_pos V)
      hf (shift I V.step (A.gather P.1)) (shift I V.step (B.gather P.1))
      (shift I V.step (C.gather P.1)) (pad I (site P (V.point (A.foot B C x)))) hη)
  apply le_of_eq
  apply congrArg (fun z : ℂ => ‖z‖^2)
  iterate 3 (apply cavg.congr; intro _ _)
  rw [site3,point3]

end Axes

end DG
end FourTerm
