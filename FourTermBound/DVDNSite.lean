module

public import FourTermBound.DVDNExtractFrame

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

namespace Spatial
variable (R : Spatial A)

def label (A : Chart p w U) (z : Pt A.total) (j : Fin A.total) := (z j:ℝ)/A.sides j

lemma label_bound {z : Pt A.total} (h : z ∈ A.box.sites) (j : Fin A.total) :
    |label A z j| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := (A.box.mem z).mp h j
  have hp : 0 < (A.sides j:ℝ) := by exact_mod_cast A.side_pos j
  have hn : 0 ≤ (z j:ℝ) := by exact_mod_cast h₁
  rw [label,abs_of_nonneg (by positivity)]
  exact ((div_le_one hp).mpr (by exact_mod_cast h₂.le)).trans (by norm_num)

def slope (i : Fin I.n) (j : Fin A.total) := A.pitch i (some j) * (R.col i j:ℝ)

def rem (i : Fin I.n) (j : Fin A.total) :=
  if I.n+32 ≤ j.val then R.slope i j else 0

def error (z : Pt A.total) (i : Fin I.n) := ∑ j, R.rem i j * label A z j

lemma small {z : Pt A.total} (h : z ∈ A.box.sites) (i : Fin I.n) :
    |R.error z i| ≤ sigma p/25 := by
  have hs : 0 < sigma p := exp_pos _
  apply other_displacement hs le_rfl A.total_pos le_rfl _ (label_bound h)
  intro j
  rw [rem]
  split
  next hh => exact R.other i j hh
  next => rw [abs_zero];positivity

lemma term (z : Pt A.total) (i : Fin I.n) (j : Fin A.total) :
    R.slope i j*label A z j = ((R.col i j*z j:ℤ):ℝ)/I.H i := by
  have hH := I.pos i
  have hj := A.side_pos j
  rw [slope,label,Chart.pitch,Int.cast_mul]
  field_simp

lemma raw (z : Pt A.total) (i : Fin I.n) :
    (R.site z i:ℝ)/I.H i = R.frame.root i + ∑ j, R.slope i j*label A z j := by
  simp only [R.term,site,Pi.add_apply,lin,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Int.cast_add,Int.cast_sum,add_mul,base,Frame.root,frame,div_eq_mul_inv,sum_mul]

lemma slope_first (i : Fin I.n) (j : Fin I.n) :
    R.slope i (A.first j) = R.frame.A i j := by
  rw [slope,Chart.pitch,A.first_side]
  rfl

lemma slope_extra (i : Fin I.n) (j : Fin 32) :
    R.slope i (A.extra j) = R.frame.tail i j := by
  rw [slope,Chart.pitch,A.extra_side]
  rfl

end Spatial
end DN
end FourTerm
