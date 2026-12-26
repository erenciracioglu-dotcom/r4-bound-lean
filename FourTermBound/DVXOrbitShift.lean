module

public import FourTermBound.DVXSharpVertical
public import FourTermBound.DVXAffineAtom
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ
open scoped ComplexConjugate

variable {m d k : ℕ}

/-- The horizontal part of an orbit moves by a vector that depends on the
shift alone. -/
lemma orbit_shift (g : Orbit m d k) (z s : Pt m) :
    g.X (z + s) = g.X z + (g.X s - g.X 0) := by
  funext j
  obtain ⟨β,a,h⟩ := g.aff j
  have hzs : g.X (z + s) j = form β a (z + s) := congrFun h (z + s)
  have hz : g.X z j = form β a z := congrFun h z
  have hs : g.X s j = form β a s := congrFun h s
  have h0 : g.X 0 j = form β a 0 := congrFun h 0
  show g.X (z + s) j = g.X z j + (g.X s j - g.X 0 j)
  rw [hzs,hz,hs,h0]
  simp only [form,Pi.add_apply,Pi.zero_apply,Int.cast_add,Int.cast_zero,mul_add,mul_zero,
    sum_add_distrib,sum_const_zero,add_zero]
  ring

/-- The horizontal part of an orbit against a row of real coefficients is an
affine function of the site. -/
lemma orbit_row (g : Orbit m d k) (c : Fin d → ℝ) :
    ∃ (β : ℝ) (a : Fin m → ℝ), ∀ z : Pt m,
      ∑ l, c l * g.X z l = β + ∑ i, a i * (z i : ℝ) := by
  have hd : ∀ l, ∃ (β : ℝ) (a : Fin m → ℝ), ∀ z : Pt m,
      g.X z l = β + ∑ i, a i * (z i : ℝ) := by
    intro l
    obtain ⟨β,a,h⟩ := g.aff l
    exact ⟨β,a,fun z => congrFun h z⟩
  choose β a h using hd
  refine ⟨∑ l, c l * β l,fun i => ∑ l, c l * a l i,fun z => ?_⟩
  have e : ∀ l, c l * g.X z l = c l * β l + ∑ i, c l * a l i * (z i : ℝ) := by
    intro l
    rw [h l z,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl (fun l _ => e l),sum_add_distrib,sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sum_mul]

/-- The central part of an orbit against an integer row changes under a
shift by an affine function of the site. -/
lemma quad_shift (g : Orbit m d k) (u : Pt k) (s : Pt m) :
    ∃ (β : ℝ) (a : Fin m → ℝ), ∀ z : Pt m,
      rowValue u (g.Z (z + s)) - rowValue u (g.Z z) = β + ∑ i, a i * (z i : ℝ) := by
  have hd : ∀ j, ∃ (β : ℝ) (a : Fin m → ℝ), ∀ z : Pt m,
      g.Z (z + s) j - g.Z z j = β + ∑ i, a i * (z i : ℝ) := by
    intro j
    obtain ⟨β,a,h⟩ := (g.quad j).derivative s
    exact ⟨β,a,fun z => congrFun h z⟩
  choose β a h using hd
  refine ⟨∑ j, (u j : ℝ) * β j,fun i => ∑ j, (u j : ℝ) * a j i,fun z => ?_⟩
  unfold rowValue
  rw [← sum_sub_distrib]
  have e : ∀ j, (u j : ℝ) * g.Z (z + s) j - (u j : ℝ) * g.Z z j =
      (u j : ℝ) * β j + ∑ i, (u j : ℝ) * a j i * (z i : ℝ) := by
    intro j
    rw [← mul_sub,h j z,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl (fun j _ => e j),sum_add_distrib,sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sum_mul]

/-- The wave of an affine function of the site is a constant times a phase. -/
lemma affine_phase (β : ℝ) (a : Fin m → ℝ) :
    ∃ χ : Pt m → ℂ, Phase m χ ∧
      ∀ z : Pt m, wave (β + ∑ i, a i * (z i : ℝ)) = wave β * χ z :=
  ⟨fun z => wave (∑ i, a i * (z i : ℝ)),⟨a,fun _ => rfl⟩,fun _ => wave.add _ _⟩

lemma cross_add_left (G : Law d k) (x y z : Vec d) :
    G.cross (x + y) z = G.cross x z + G.cross y z := by
  funext j
  simp only [Law.cross,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma rowValue_add (u : Pt k) (x y : Vec k) :
    rowValue u (x + y) = rowValue u x + rowValue u y := by
  simp only [rowValue,Pi.add_apply,mul_add,sum_add_distrib]

/-- The cross term against an integer row is linear in its first argument. -/
lemma row_cross_left (G : Law d k) (u : Pt k) (x y : Vec d) :
    rowValue u (G.cross x y) =
      ∑ i, (∑ j, ∑ l, (u j : ℝ) * (G.Ω j i l : ℝ) * y l) * x i := by
  unfold rowValue Law.cross
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- The cross term against an integer row is linear in its second argument. -/
lemma row_cross_right (G : Law d k) (u : Pt k) (x y : Vec d) :
    rowValue u (G.cross x y) =
      ∑ l, (∑ j, ∑ i, (u j : ℝ) * (G.Ω j i l : ℝ) * x i) * y l := by
  unfold rowValue Law.cross
  simp only [mul_sum,sum_mul]
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

end DX
end FourTerm
