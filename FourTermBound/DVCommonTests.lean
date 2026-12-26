module

public import FourTermBound.DVItemCount
public import FourTermBound.DVDJInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Cover
variable {d k n : ℕ} {R b r : ℝ} {F : Test d k}

variable {G : Law d k} {x y z : Point d k}

variable (hR : 100 ≤ R)

variable {s : Finset (Pt n)} {a : Pt n → ℝ} {A : Item} {C D : ℕ} {t : ℝ}


lemma fmt_inc (h : C ≤ D) (t : ℝ) (x y : ℕ) :
    fmt C (complexity t) x y ≤ fmt D (complexity t) x y := by
  have hl := complexity_lower t
  have he : 0 ≤ log (2*complexity t) := log_nonneg (by linarith only [hl])
  have hp : 0 ≤ complexity t := by linarith only [hl]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (pow_nonneg hp _)) (pow_nonneg he _)

lemma grow (h : C ≤ D) (hb : R ≤ b) (hA : A.allowed C R t) : A.allowed D b t :=
  ⟨⟨hA.1.1.trans (fmt_inc h t _ _),hA.1.2.trans (fmt_inc h t _ _)⟩,hA.2.increase hb⟩

def fixed (hR : 100 ≤ R) (C : ℕ) (b t : ℝ) :=
  (family hR).filter fun A => A.allowed C b t

lemma fixed_card (C : ℕ) (b t : ℝ) : ((fixed hR C b t).card:ℝ) ≤ exp (R^6) :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_family hR)

lemma fixed_ok (ha : A ∈ fixed hR C b t) : A.allowed C b t := (mem_filter.mp ha).2

def scored (A : Item) (s : Finset (Pt n)) (a : Pt n → ℝ) (v : ℝ) : Prop :=
  ∃ g : Orbit n A.d A.k, v ≤ avg s fun i => a i * g.test A.F i

theorem common (h : C ≤ D) (hb : R^5 ≤ b)
    (hA : A.allowed C R t) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 2)
    (hg : scored A s a (exp (-R))) :
    ∃ B ∈ fixed hR D b t, scored B s a (exp (-(R^5))) := by
  obtain ⟨g,hg⟩ := hg
  obtain ⟨z,hz⟩ := select (g:=fun i => (g.X i,g.Z i)) hR hA.2 hs ha hg
  have he := eligible hA.2
  refine ⟨⟨A.d,A.k,normalized A.F.G hR z⟩,mem_filter.mpr
    ⟨family_mem hR he z,grow h hb ⟨hA.1,allowed hR he z⟩⟩,g,hz⟩

end DI.Cover
end FourTerm
