module

public import FourTermBound.DVVolumeInsert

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

variable (x : Pt I.n) {G : Insert A}
variable {β : Type} {b' : ℝ} (s : Finset β) (L : β → Segment A b') (c : β → ℝ)

def occupies (s : Vec I.n) (e : Vec 32) (t : Vec (rest p A.a)) :=
  s ∈ J.primary.region ∧ e ∈ J.extra.region ∧ t ∈ J.paired.region

structure Interior (J : Segment A b) (V : Segment A b') : Prop where
  piv : V.primary.region ⊆ J.primary.region
  extra : V.extra.region ⊆ J.extra.region
  last : V.paired.region ⊆ J.paired.region

lemma included {V : Segment A b'} (hs : Interior J V) :
    V.domain R x ⊆ J.domain R x := fun _ h => ⟨hs.extra h.1,hs.piv h.2⟩

variable (hb : B p ≤ b') (sub : ∀ i ∈ s, Interior J (L i)) (hn : ∀ i ∈ s, 0 ≤ c i)
  (hg : Valid G)
  (hw : ∀ e t, e ∈ J.domain R x → t ∈ J.paired.region →
    (∑ i ∈ s, if e ∈ (L i).domain R x ∧ t ∈ (L i).paired.region then c i else 0) ≤ G e t)

include hb sub hn hg hw

lemma physical_lower (e : Vec 32) :
    ∑ i ∈ s, c i * (L i).physical R h x (fun _ _ => 1) e ≤ J.physical R h x G e := by
  by_cases he : e ∈ J.domain R x
  · let d := fun i => if e ∈ (L i).domain R x then c i else 0
    have hp : ∀ i ∈ s, 0 ≤ d i := fun i hi => by unfold d; split; exact hn i hi; exact le_rfl
    have ht : ∀ t ∈ J.paired.region, ∑ i ∈ s,
        (L i).paired.region.indicator (fun _ => d i) t ≤ G e t := by
      intro t hu
      apply le_trans _ (hw e t he hu)
      apply sum_le_sum
      intro i _
      by_cases h₁ : e ∈ (L i).domain R x <;>
        by_cases h₂ : t ∈ (L i).paired.region <;> simp [Set.indicator,d,h₁,h₂]
    have hu := R.D.sum_parts J.paired h J.room
      hb
      s (fun i => (L i).paired) (fun i hi => (sub i hi).last)
      (realTarget A x) d hp (G e) (J.inner_int R h x hg e) ht
    rw [physical,Set.indicator_of_mem he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hu R.R.frame.unscaled.jac_nn)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold physical d
    by_cases hi : e ∈ (L i).domain R x
    · rw [Set.indicator_of_mem hi,ite_eq_left hi,mul_left_comm]
      exact le_rfl
    rw [Set.indicator_of_notMem hi,ite_eq_right hi,mul_zero,zero_mul,mul_zero]
  have h₀ (i) (hi : i ∈ s) : e ∉ (L i).domain R x :=
    fun hh => he (J.included R x (sub i hi) hh)
  rw [physical,Set.indicator_of_notMem he]
  exact (sum_eq_zero (fun i hi => by rw [physical,Set.indicator_of_notMem (h₀ i hi),mul_zero])).le

theorem real_lower :
    ∑ i ∈ s, c i * ((L i).vol * (L i).volumeAt R h x) ≤ J.vol * J.read R h x G := by
  have hv (i) := Expected.mul (c i) ((L i).content_formula R h x valid_one)
  have hi := J.content_formula R h x hg
  have hf := integrable_finsetSum s fun i _ => (hv i).finite
  have he := integral_mono hf hi.finite (J.physical_lower R h x s L c hb sub hn hg hw)
  rw [integral_finsetSum s (fun i _ => (hv i).finite),hi.value] at he
  apply le_trans _ he
  apply sum_le_sum
  intro i _
  rw [(hv i).value,one_read]

end Segment
end DN
end FourTerm
