module

public import FourTermBound.DVClassMean
public import FourTermBound.DVDFCovariance

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}


variable {α β : Type} {B : Finset α} {E F G J : α → ℝ}

/-- Compare an average of products on one class with its product of averages. -/
lemma within (hh : B.Nonempty) (he : |avg B E| ≤ ε)
    (hc : ∀ y ∈ B, |F y| ≤ J y)
    (h : ∀ x ∈ B, ∀ y ∈ B, E x*(F x-F y) ≤ G x + G y) :
    avg B (fun x => E x * F x) ≤ avg B (fun x => ε*J x+2*G x) := by
  have hu : avg B (fun x => E x * F x) - avg B E * avg B F ≤ 2*avg B G := by
    have hv := avg.mono (s:=B) fun x hx => avg.mono (s:=B) fun y hy => h x hx y hy
    simp only [mul_sub,avg.add,avg.sub,avg.const hh,avg.mul,avg.mul_right] at hv
    linarith only [hv]
  have hp : 0 ≤ ε := (abs_nonneg _).trans he
  have hm : avg B E*avg B F ≤ ε*avg B J := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul he ((avg.abs_le_avg B F).trans (avg.mono hc)) (abs_nonneg _) hp
  rw [avg.add,avg.mul,avg.mul]
  linarith only [hu,hm]

lemma by_class [DecidableEq β] (key : α → β) (hh : B.Nonempty)
    (h : ∀ a ∈ B, let C := B.filter (fun x => key x = key a)
      avg C E ≤ avg C F) : avg B E ≤ avg B F := by
  by_contra! he
  have ht : 0 < avg B (fun x => E x-F x) := by rw [avg.sub]; exact sub_pos.mpr he
  obtain ⟨a,ha,hw⟩ := avg.class_select key hh ht
  rw [avg.sub] at hw
  exact (h a ha).not_gt (sub_pos.mp hw)

lemma within_classes [DecidableEq β] (key : α → β) (hh : B.Nonempty)
    (he : ∀ a ∈ B, |avg (B.filter fun x => key x = key a) E| ≤ ε)
    (hc : ∀ y ∈ B, |F y| ≤ J y)
    (h : ∀ x ∈ B, ∀ y ∈ B, key x = key y → E x*(F x-F y) ≤ G x + G y) :
    avg B (fun x => E x * F x) ≤ avg B (fun x => ε*J x+2*G x) := by
  apply by_class key hh
  intro a ha
  exact within ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩ (he a ha)
    (fun y hy => hc y (mem_filter.mp hy).1)
    fun x hx y hy => h _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end DF.Paths
end FourTerm
