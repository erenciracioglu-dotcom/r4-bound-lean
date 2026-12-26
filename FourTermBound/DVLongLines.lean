module

public import FourTermBound.DVInterpolation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {x y a b : ℝ} {S : ℝ → Prop}

def Reach (S : ℝ → Prop) (L x y : ℝ) :=
  S (x+L*(y-x)) ∧ S (x+2*L*(y-x))

def Choices (S : ℝ → Prop) (L x y : ℝ) := Reach S L x y ∨ Reach S L y x

lemma direct (hL : 1 ≤ L) (hs : ∀ t, a ≤ t → t < b → S t)
    (hx : a ≤ x) (hy : y ≤ b) (hh : x < y) (hd : 4*L*(y-x) ≤ b-a) :
    Choices S L x y := by
  have hp : 0 < L*(y-x) := mul_pos (by linarith only [hL]) (sub_pos.mpr hh)
  by_cases ht : x+2*L*(y-x) < b
  · left
    constructor <;> apply hs <;> linarith only [hx,hp,ht]
  right
  constructor <;> apply hs <;> linarith only [hy,hp,ht,hd,hh]

lemma pick (hL : 1 ≤ L) (hs : ∀ t, a ≤ t → t < b → S t)
    (hx : S x) (hl : a ≤ x ∧ x ≤ b) (hu : a ≤ y ∧ y ≤ b)
    (hd : 4*L*|x-y| ≤ b-a) : Choices S L x y := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)] at hd
    exact direct hL hs hl.1 hu.2 h hd
  · left; simp [Reach,hx]
  rw [abs_of_pos (sub_pos.mpr h)] at hd
  exact Or.symm (direct hL hs hu.1 hl.2 h hd)

lemma both (hx : S x) (hy : S y) (h : Choices S L x y) :
    ∃ z, Reach S L x z ∧ Reach S L y z := by
  rcases h with h|h
  · exact ⟨y,h,by simp [Reach,hy]⟩
  exact ⟨x,by simp [Reach,hx],h⟩

lemma together (S : Fin n → ℝ → Prop) {x y : Vec n}
    (hx : ∀ i, S i (x i)) (hy : ∀ i, S i (y i))
    (h : ∀ i, Choices (S i) L (x i) (y i)) :
    Bridge (fun v => ∀ i, S i (v i)) L x y := by
  choose z hz using fun i => both (hx i) (hy i) (h i)
  exact ⟨hx,hy,z,fun i => (hz i).1.1,fun i => (hz i).1.2,
    fun i => (hz i).2.1,fun i => (hz i).2.2⟩

lemma weaken {P Q : Vec n → Prop} {x y : Vec n} (h : Bridge P L x y)
    (hf : ∀ v, P v → Q v) : Bridge Q L x y := by
  obtain ⟨ha,hb,z,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hf _ ha,hf _ hb,z,hf _ h₁,hf _ h₂,hf _ h₃,hf _ h₄⟩

end DN.Stretch
end FourTerm
