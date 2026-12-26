module

public import FourTermBound.DVSignedMesh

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


def point (D : β → ℝ) (u : Pt a) (z : Vec a) : Vec a :=
  join e (first e z) (scaled D (code D (last e z) + last e u))

def index (D : β → ℝ) (u : Pt a) (z : Vec a) : Pt a :=
  join e (first e u) (code D (last e z) + last e u)

lemma shift_index (D : β → ℝ) (u : Pt a) (z : Vec a) :
    index e D u z = u + join e 0 (code D (last e z)) := by
  ext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [index,first,last,add_comm]

lemma point_close (hd : ∀ i, 0 < D i) (hu : u ∈ DQ.cube a q)
    (hr : 0 ≤ r) (he : ∀ i, (q:ℝ) ≤ r * D i) (z : Vec a) (i) :
    |point e D u z i-z i| ≤ r := by
  obtain ⟨i,rfl⟩ := e.surjective i
  unfold point
  cases i with
  | inl i => simpa only [join_left,first,sub_self,abs_zero] using hr
  | inr i =>
    rw [join_right]
    have h := DQ.cube_mem.mp hu (e (.inr i))
    have h₁ : 0 ≤ ((last e u i:ℤ):ℝ) := by exact_mod_cast h.1
    have h₂ : ((last e u i:ℤ):ℝ)+1 ≤ q := by
      exact_mod_cast (show u (e (.inr i))+1 ≤ (q:ℤ) by omega)
    let y := last e z
    change |scaled D (code D y + last e u) i-y i| ≤ r
    rw [scaled,Pi.add_apply,Int.cast_add,add_div,add_sub_right_comm]
    have hc := cell_close hd ((in_cell hd (t:=y)).mpr rfl) i
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (div_nonneg h₁ (hd i).le)]
    apply (add_le_add_left hc _).trans
    rw [← one_div,← add_div,div_le_iff₀ (hd i),add_comm]
    exact h₂.trans (he i)

structure Test (q a : ℕ) (L : ℝ) (R : Pt a → Vec a → ℝ) : Prop where
  period : ∀ m m', Matches q m m' → ∀ z, R m z = R m' z
  meas : ∀ m, Measurable (R m)
  cap : ∀ m z, |R m z| ≤ L
  vanish : ∀ m z, R m z ≠ 0 → ∀ i, |z i| ≤ 1
  lip : ∀ m z z' r, 0 ≤ r → (∀ i, |z i - z' i| ≤ r) → |R m z-R m z'| ≤ L*r

def box2 (a : ℕ) := Set.Icc (fun _ : Fin a => (-2:ℝ)) (fun _ => 2)

lemma box2_size (a : ℕ) : volume.real (box2 a) = 4^a := by
  simp only [box2,measureReal_def,Real.volume_Icc_pi,prod_const,card_univ,
    Fintype.card_fin,ENNReal.toReal_pow]
  norm_num

lemma bounded_integrable {G : Vec a → ℝ} (hm : Measurable G)
    (hc : ∀ z, |G z| ≤ L) (hs : ∀ z, G z ≠ 0 → z ∈ box2 a) :
    Integrable G volume := by
  have hi : Integrable ((box2 a).indicator (fun _ => L)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ box2 a
  · rw [Set.indicator_of_mem hz]
    exact hc _
  rw [Set.indicator_of_notMem hz,not_ne_iff.mp (mt (hs z) hz),abs_zero]

end DL.Reindex
end FourTerm
