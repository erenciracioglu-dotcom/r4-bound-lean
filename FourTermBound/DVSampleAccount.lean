module

public import FourTermBound.DVSiteList
public import FourTermBound.DVFinalBudget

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

variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (M : Finset (Pt I.n → ℝ))
  {β : Type} (s : Finset β) (V : β → Segment A b) (c : β → Pt I.n → ℝ)

def successful : Prop :=
  Z.V.support.card * (1 + DI.threshold (B p)/2) ≤
    ∑ i ∈ s, (V i).V.support.card * (V i).along R (c i)

def checked (h : RealSize p A.a) (R : Drawn A) (M : Finset (Pt I.n → ℝ)) (b : ℝ) :=
  ∀ g ∈ M, Close h b R g

variable (z : ℝ)

theorem account (hp : 0 < z) (he : 4*exp (-b) ≤ DI.threshold (B p)/4)
    (hn : ∑ i ∈ s, ((V i).V.support.card:ℝ) ≤ z)
    (hf : ∀ i ∈ s, (V i).along R (c i) ≤ (V i).scalarMean R h (c i) + 2*exp (-b))
    (hs : z * (1 + DI.threshold (B p)/2) ≤ ∑ i ∈ s, (V i).V.support.card * (V i).along R (c i))
    {u v : ℝ} (hu : u ≤ 1 + 2*exp (-b))
    (hv : ∑ i ∈ s, (V i).V.support.card * (V i).scalarMean R h (c i) ≤ z*(u+v)) :
    DI.threshold (B p)/4 ≤ v := by
  have ht := hs.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hf i hi) (Nat.cast_nonneg _))
  simp_rw [mul_add (↑(V _).V.support.card:ℝ),sum_add_distrib,← sum_mul] at ht
  have h₁ := (mul_le_mul_iff_right₀ hp).mp
    (show z*(1 + DI.threshold (B p)/2) ≤ z*((u+v)+2*exp (-b)) by
      rw [mul_add z (u+v)]
      exact ht.trans (add_le_add hv (mul_le_mul_of_nonneg_right hn (by positivity))))
  linarith only [h₁,he,hu]

variable {R h M}
lemma menu_exists {Q : Rule (Drawn A)} (hs : ScalarBound h Q b)
    (hb : 100 ≤ b) (hc : ∀ g ∈ M, ∀ i ∈ I.sites, |g i| ≤ 2) (hm : (M.card:ℝ) ≤ exp b)
    (P : Drawn A → Prop) (hg : ∀ R, P R → R.Good)
    (hp : exp (-b) ≤ Q.prob P) : ∃ R ∈ Q.nodes, P R ∧ checked h R M b := by
  let N := M.image fromSite
  have hu : ∀ g ∈ N, ∀ i ∈ I.sites, ‖g i‖ ≤ 1 := by
    intro g h i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    rw [fromSite,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hc f hf i hi]
  have hn : (N.card:ℝ) ≤ exp b := (Nat.cast_le.mpr card_image_le).trans hm
  have he := (hs.menu h hb N hu hn).trans_lt ((list_exception hb).trans_le hp)
  obtain ⟨R,hr,hg',hv⟩ := occurs ((sub_pos.mpr he).trans_le (Q.discard _ _))
  exact ⟨R,hr,hg',fun g h => close_of_good (hg R hg') fun hx =>
    hv ⟨fromSite g,mem_image_of_mem fromSite h,hx⟩⟩

end Segment
end DN
end FourTerm
