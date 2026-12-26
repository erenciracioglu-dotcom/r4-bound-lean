module

public import FourTermBound.DVStaggeredGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable {D : β → ℝ} {R : Pt a → Vec a → ℝ} {L r : ℝ} {u : Pt a} {z : Vec a}


namespace Test
variable (ht : Test q a L R)
include ht

lemma contained (m : Pt a) (z : Vec a) (h : R m z ≠ 0) : z ∈ box2 a := by
  have he (i) := abs_le.mp ((ht.vanish m z h i).trans (by norm_num : (1:ℝ) ≤ 2))
  exact ⟨fun i => (he i).1,fun i => (he i).2⟩

lemma int (m : Pt a) : Integrable (R m) :=
  bounded_integrable (ht.meas m) (ht.cap m) (ht.contained m)

lemma shifted_support (hd : ∀ i, 0 < D i) (hu : u ∈ DQ.cube a q)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : ∀ i, (q:ℝ) ≤ r * D i)
    (z : Vec a) (hz : shifted e D R u z ≠ 0) : z ∈ box2 a := by
  have hh (i) : |z i| ≤ 2 := by
    have h₁ := ht.vanish (index e D u z) (point e D u z) hz i
    have h₂ := point_close e hd hu hr he z i
    rw [abs_sub_comm] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hr']
  exact ⟨fun i => (abs_le.mp (hh i)).1,fun i => (abs_le.mp (hh i)).2⟩

lemma shifted_error (hq : 0 < q) (hd : ∀ i, 0 < D i) (hr : 0 ≤ r)
    (he : ∀ i, (q:ℝ) ≤ r * D i) (z : Vec a) :
    |avg (DQ.cube a q) (fun u => shifted e D R u z) -
      avg (DQ.cube a q) (fun u => R u z)| ≤ L*r := by
  have hh : (avg (DQ.cube a q) fun u => R (index e D u z) z) =
      avg (DQ.cube a q) (fun u => R u z) := by
    simp only [shift_index]
    exact DQ.shift_avg hq (f:=fun u => R u z) (fun x y h => ht.period _ _ h z) _
  rw [← hh,← avg.sub]
  apply avg.abs_le (DQ.cube_nonempty a hq)
  intro u hu
  exact ht.lip (index e D u z) _ _ _ hr (point_close e hd hu hr he z)

variable [Fintype β]

lemma shifted_int (hd : ∀ i, 0 < D i) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ i, (q:ℝ) ≤ r * D i) (u) (hu : u ∈ DQ.cube a q) :
    Integrable (shifted e D R u) :=
  bounded_integrable (shifted_meas e hd ht.meas u)
    (fun z => ht.cap (index e D u z) (point e D u z)) (shifted_support e ht hd hu hr hr' he)

theorem error (hq : 0 < q) (hd : ∀ i, 0 < D i) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : ∀ i, (q:ℝ) ≤ r * D i) :
    |avg (DQ.cube a q) (fun u => ∫ z, shifted e D R u z) -
      avg (DQ.cube a q) (fun u => ∫ z, R u z)| ≤ L*r*4^a := by
  let S := fun z => avg (DQ.cube a q) fun u => shifted e D R u z
  let C := fun z => avg (DQ.cube a q) fun u => R u z
  have hs : Expected volume S _ := Expected.mean (DQ.cube a q) fun u hu =>
    Expected.start (shifted_int e ht hd hr hr' he u hu)
  have hc : Expected volume C _ := Expected.mean (DQ.cube a q) fun u _ =>
    Expected.start (ht.int u)
  have h₀ : (box2 a).indicator (fun z => S z - C z) = (fun z => S z - C z) := by
    funext z
    by_cases hz : z ∈ box2 a
    · exact Set.indicator_of_mem hz _ 
    rw [Set.indicator_of_notMem hz]
    have h₁ (u) (hu : u ∈ DQ.cube a q) := not_ne_iff.mp
      (mt (shifted_support e ht hd hu hr hr' he z) hz)
    have h₂ (u) := not_ne_iff.mp (mt (ht.contained u z) hz)
    simp only [S,C,avg,sum_eq_zero h₁,h₂,sum_const_zero,zero_div,sub_zero]
  rw [← hs.value,← hc.value,← integral_sub hs.finite hc.finite,← h₀,
    integral_indicator (show MeasurableSet (box2 a) from measurableSet_Icc),← Real.norm_eq_abs,← box2_size a]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    fun z _ => by rw [Real.norm_eq_abs]; exact shifted_error e ht hq hd hr he z

end Test

end DL.Reindex
end FourTerm
