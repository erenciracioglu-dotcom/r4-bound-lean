module

public import FourTermBound.DVRealLower
public import FourTermBound.DVLongBands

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs)

lemma split_left {i j k : ℕ} (g : Fin (i+j+k) → ℝ) :
    (∏ a, g a) =
      (∏ a, g (Fin.castAdd k (Fin.castAdd j a))) *
        (∏ a, g (Fin.castAdd k (Fin.natAdd i a))) *
        ∏ a, g (Fin.natAdd (i+j) a) := by
  rw [Fin.prod_univ_add,Fin.prod_univ_add]

lemma split_right {i j k : ℕ} (g : Fin (i+(j+k)) → ℝ) :
    (∏ a, g a) =
      (∏ a, g (Fin.castAdd (j+k) a)) *
        (∏ a, g (Fin.natAdd i (Fin.castAdd k a))) *
        ∏ a, g (Fin.natAdd i (Fin.natAdd j a)) := by
  rw [Fin.prod_univ_add,Fin.prod_univ_add,mul_assoc]

lemma number :
    (J.V.support.card:ℝ) = J.indices.support.card *
      (J.large.support.card:ℝ) * J.smallPart.support.card := by
  simp only [DI.support_card]
  exact split_right (i:=A.longs) (j:=A.large.n) (k:=A.small.n) (fun i => J.V.len i)

lemma vol_formula :
    J.vol = ∏ i : Fin A.longs, J.bands.width i := by
  rw [vol,Band.content,Band.content,Band.content]
  exact (split_left (i:=I.n) (j:=32) (k:=rest p A.a) J.bands.width).symm

lemma volume_count :
    (T p:ℝ)^A.longs * J.vol =
      (J.V.step:ℝ)^A.longs * J.indices.support.card := by
  rw [J.vol_formula,DI.support_card]
  have he (i) : J.bands.width i = (J.V.step:ℝ)*J.indices.len i/T p := by
    rw [mul_comm]
    rfl
  simp_rw [he]
  rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (pow_pos (time_pos p) _).ne']

lemma in_parent {b' : ℝ} (K : Segment A b') (hs : J.V.support ⊆ K.V.support) :
    J.smallPart.support ⊆ K.smallPart.support ∧ J.large.support ⊆ K.large.support := by
  have hu : ∀ i, J.V.axis i ⊆ K.V.axis i := by
    intro i y hy
    obtain ⟨z,hz⟩ := J.V.present
    have ht : Function.update z i y ∈ J.V.support := by
      rw [J.V.mem_support]
      intro k
      by_cases h : k = i
      · subst k; simpa using hy
      rw [Function.update_of_ne h]
      exact (J.V.mem_support z).mp hz k
    simpa using (K.V.mem_support _).mp (hs ht) i
  constructor
  · intro y hy
    rw [K.smallPart.mem_support]
    exact fun i => hu _ ((J.smallPart.mem_support _).mp hy i)
  intro y hy
  rw [K.large.mem_support]
  exact fun i => hu _ ((J.large.mem_support _).mp hy i)

end Segment
end DN
end FourTerm
