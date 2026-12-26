module

public import FourTermBound.DVBillOrder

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

open DQ
variable {G : Panel A} {b' : ℝ} {β : Type} (s : Finset β) (L : β → Segment A b')
    (c : β → ℝ)

def contains (s : Vec I.n) (e : Vec 32) (t : Vec (rest p A.a)) :=
  J.sees u v r ∧ J.occupies s e t

structure Packing (J : Segment A b) (s : Finset β) (L : β → Segment A b') : Prop where
  within : ∀ i ∈ s, (L i).V.support ⊆ J.V.support
  spaces : ∀ i ∈ s, Interior J (L i)
  labels : ∀ i ∈ s, ∀ u v r, (L i).sees u v r → J.sees u v r
  apart : ∀ u v r x e t, ∀ i ∈ s, ∀ j ∈ s,
    (L i).contains u v r x e t → (L j).contains u v r x e t → i = j

def Major (R : Drawn A) (x : Pt I.n) (J : Segment A b)
    (u : Pt A.small.n) (v : Pt A.large.n) (r : Pt A.longs) (g : Insert A) (z : ℝ) :=
  ∀ e t, J.contains u v r (R.R.frame.unscaled.solve (normalized I x) e) e t → z ≤ g e t

lemma contains_iff (e : Vec 32) (t : Vec (rest p A.a)) :
    J.contains u v r (R.R.frame.unscaled.solve (normalized I x) e) e t ↔
      J.sees u v r ∧ e ∈ J.domain R x ∧ t ∈ J.paired.region := by
  simp only [contains,occupies,domain,Frame.allowed,Set.mem_inter_iff,Set.mem_preimage]
  tauto

lemma disjoint_terms (P : β → Prop) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ i ∈ s, P i → c i ≤ z)
    (ha : ∀ i ∈ s, ∀ j ∈ s, P i → P j → i = j) :
    (∑ i ∈ s, if P i then c i else 0) ≤ z := by
  by_cases ht : ∃ i ∈ s, P i
  · obtain ⟨i,hi,hp⟩ := ht
    rw [sum_eq_single_of_mem i hi,ite_eq_left hp]
    · exact h i hi hp
    exact fun j hj hne => ite_eq_right fun hh => hne (ha j hj i hi hh hp)
  push Not at ht
  rw [sum_eq_zero (fun i hi => ite_eq_right (ht i hi))]
  exact hz

variable (hb : B p ≤ b') (hp : Packing J s L)
  (hn : ∀ i ∈ s, 0 ≤ c i) (hv : Regular G)
  (hg : ∀ u v r e t, 0 ≤ G u v r e t)
  (hl : ∀ i ∈ s, ∀ u v r, Major R x (L i) u v r (G u v r) (c i))

include hb hp hn hv hg hl
lemma piece_compare :
    ∑ i ∈ s, c i * (L i).cells R h x (ones A) u v r ≤ J.cells R h x G u v r := by
  by_cases hs : J.sees u v r
  · let d := fun i => if (L i).sees u v r then c i else 0
    have hd : ∀ i ∈ s, 0 ≤ d i := fun i hi => by unfold d; split; exact hn i hi; exact le_rfl
    have ht (e t) :
        (∑ i ∈ s, if e ∈ (L i).domain R x ∧ t ∈ (L i).paired.region then d i else 0) ≤
          G u v r e t := by
      let P := fun i => (L i).contains u v r (R.R.frame.unscaled.solve (normalized I x) e) e t
      apply le_trans _ (disjoint_terms s c P (hg _ _ _ _ _)
        (fun i hi => hl i hi u v r e t) (hp.apart u v r _ e t))
      apply sum_le_sum
      intro i _
      rw [show P i ↔ _ from (L i).contains_iff R x u v r e t]
      unfold d
      split_ifs <;> first | exact le_rfl | tauto
    simp only [cells,cellTerm,ite_eq_left hs]
    apply le_trans _ (J.real_lower R h x s L d hb hp.spaces hd (hv u v r) (fun e t _ _ => ht e t))
    apply sum_le_sum
    intro i _
    by_cases hh : (L i).sees u v r
    · simp only [d,ite_eq_left hh]
      rw [← one_read]
      exact le_rfl
    simp [hh,d]
  have he (i) (hi : i ∈ s) : ¬ (L i).sees u v r :=
    fun h => hs (hp.labels i hi u v r h)
  rw [cells,cellTerm,ite_eq_right hs]
  exact (sum_eq_zero (fun i hi => by rw [cells,cellTerm,ite_eq_right (he i hi),mul_zero])).le

lemma packed_mean (hper : Periodic G) :
    ∑ i ∈ s, c i * ((L i).V.support.card * (L i).labelMean R h x (ones A)) ≤
      J.V.support.card * J.labelMean R h x G := by
  rw [J.count_mean R h x hper]
  apply le_trans _ (J.bill_compare R x s c (fun i => (L i).cells R h x (ones A))
    (J.cells R h x G) (fun u v r => J.piece_compare R h x u v r s L c hb hp hn hv hg hl))
  apply sum_le_sum
  intro i hi
  rw [(L i).extend_mean R h x J ones_period (hp.within i hi)]

end Segment
end DN
end FourTerm
