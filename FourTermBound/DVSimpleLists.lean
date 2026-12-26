module

public import FourTermBound.DVFixedCase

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


variable (g : Vec Z.item.d × Vec Z.item.k)


def bothSigns (I : Box) (a : Pt I.n → ℝ) :=
  (∃ x ∈ I.sites, a x < 0) ∧ (∃ x ∈ I.sites, 0 < a x)

def varies (Z : Window A) := ∃ g h, Z.item.F.read g ≠ Z.item.F.read h

lemma low_variation (h : ¬ varies Z) : nearly Z a₁ 0 := by
  intro x _ z
  have he : Z.item.F.read z = Z.item.F.read 0 := by
    by_contra hn
    exact h ⟨z,0,hn⟩
  rw [he]
  exact le_add_of_nonneg_right (div_nonneg (exp_pos _).le (by norm_num))

lemma unsigned (h : ∀ x ∈ I.sites, 0 ≤ a₁ x) (ha : ∀ x ∈ I.sites, |a₁ x| ≤ 1) :
    ∃ g, nearly Z a₁ g := by
  let S := Set.range Z.item.F.read
  have hs : S.Nonempty := ⟨_,0,rfl⟩
  have hu : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (Z.item.F.cap _ _).2
  have hp : 0 < DI.threshold (B p)/2 := div_pos (exp_pos _) (by norm_num)
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := exists_lt_of_lt_csSup hs (sub_lt_self (sSup S) hp)
  refine ⟨g,?_⟩
  intro x hx z
  have he : Z.item.F.read z ≤ Z.item.F.read g + DI.threshold (B p)/2 := by
    linarith only [hg,le_csSup hu (show Z.item.F.read z ∈ S from ⟨z,rfl⟩)]
  apply (mul_le_mul_of_nonneg_left he (h x hx)).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hp.le (abs_le.mp (ha x hx)).2)

lemma positive_at (hw : winning Z a₁ R) : ∃ x ∈ I.sites, 0 < a₁ x := by
  obtain ⟨u,hu⟩ := hw.2
  obtain ⟨z,hz,he⟩ := avg.select ((exp_pos _).trans_le hu) Z.V.present
  refine ⟨_,R.R.into (Z.fits.subset hz),?_⟩
  exact lt_of_not_ge fun h => he.not_ge
    (mul_nonpos_of_nonpos_of_nonneg h (Z.item.F.cap _ _).1)

variable {Q : Rule (Drawn A)}
def SignedLists (Q : Rule (Drawn A)) (b : ℝ) : Prop :=
  ∀ (Z : Window A) (a : Pt I.n → ℝ), (∀ i ∈ I.sites, |a i| ≤ 1) →
    bothSigns I a → varies Z →
    DI.threshold (B p) ≤ Q.prob (winning Z a) →
      ∃ M, ListOK b M ∧ exp (-b) ≤ Q.prob (Prepared b M Z a)

theorem fixed_lists (hb : B p ≤ b) (hc : B p ^ 5 ≤ b)
    (ha : ∀ i ∈ I.sites, |a₁ i| ≤ 1)
    (hh : ∃ g, nearly Z a₁ g) (hw : DI.threshold (B p) ≤ Q.prob (winning Z a₁)) :
    ∃ M, ListOK b M ∧ exp (-b) ≤ Q.prob (Prepared b M Z a₁) := by
  obtain ⟨g,hg⟩ := hh
  exact ⟨_,fixed_list Z a₁ g (A.big.trans hb) ha,
    (exp_monotone (neg_le_neg hc)).trans (hw.trans (Rule.prob_mono
      (fun R _ hr => fixed_prepared R Z a₁ g hb hr hg)))⟩

theorem SignedLists.all_cases (hb : B p ≤ b) (hc : B p ^ 6 ≤ b)
    (hs : SignedLists Q b) : Lists Q b := by
  intro Z a ha hw
  obtain ⟨R,_,hr⟩ := occurs ((exp_pos _).trans_le hw)
  have ht := (pow_le_pow_right₀ (show 1 ≤ B p by linarith only [A.big]) (by decide : 5 ≤ 6)).trans hc
  by_cases hz : varies Z
  · by_cases hn : ∃ i ∈ I.sites, a i < 0
    · exact hs Z a ha ⟨hn,positive_at R Z a hr⟩ hz hw
    push Not at hn
    exact fixed_lists Z a hb ht ha (unsigned Z a hn ha) hw
  exact fixed_lists Z a hb ht ha ⟨0,low_variation Z a hz⟩ hw

end Segment
end DN
end FourTerm
