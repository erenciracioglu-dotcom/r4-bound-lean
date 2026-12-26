module

public import FourTermBound.DVDMCompare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local
variable {α : Type} {n : ℕ} {p : α → Vec n} {f : α → ℝ} {b L r t : ℝ}

lemma triangle {x y z : Vec n} (h : bounds x y r) (h' : bounds y z t) :
    bounds x z (r+t) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨c,hc⟩ := h' i
  refine ⟨a+c,?_⟩
  rw [Int.cast_add,show x i-z i-((a:ℝ)+c) = (x i-y i-a)+(y i-z i-c) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hc)

def options (p : α → Vec n) (f : α → ℝ) (L : ℝ) (x : Vec n) : Set ℝ :=
  {v | v = 1 ∨ ∃ y r, 0 ≤ r ∧ bounds x (p y) r ∧ v = f y + L*r}

def extension (p : α → Vec n) (f : α → ℝ) (L : ℝ) (x : Vec n) :=
  sInf (options p f L x)

lemma available (p : α → Vec n) (f : α → ℝ) (L : ℝ) (x : Vec n) :
    (options p f L x).Nonempty := ⟨1,Or.inl rfl⟩

lemma lower (hL : 0 ≤ L) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : α → Vec n) (x : Vec n) : 0 ∈ lowerBounds (options p f L x) := by
  rintro v (rfl | ⟨y,r,hr,_,rfl⟩)
  · exact zero_le_one
  exact add_nonneg (hf _).1 (mul_nonneg hL hr)

lemma ext_cap (hL : 0 ≤ L) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : α → Vec n) (x : Vec n) : 0 ≤ extension p f L x ∧ extension p f L x ≤ 1 :=
  ⟨le_csInf (available _ _ _ _) (lower hL hf p x),
    csInf_le ⟨0,lower hL hf p x⟩ (Or.inl rfl)⟩

lemma ext_one (hL : 0 ≤ L) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : α → Vec n) {x z : Vec n} (hr : 0 ≤ r) (h : bounds x z r) :
    extension p f L x - L*r ≤ extension p f L z := by
  apply le_csInf (available _ _ _ _)
  rintro v (rfl|⟨y,t,ht,hy,rfl⟩)
  · exact (sub_le_self _ (mul_nonneg hL hr)).trans (ext_cap hL hf p x).2
  have hh : extension p f L x ≤ f y + L*(r+t) :=
    csInf_le ⟨0,lower hL hf p x⟩ (Or.inr ⟨y,r+t,add_nonneg hr ht,triangle h hy,rfl⟩)
  linarith only [hh]

lemma ext_distance (hL : 0 ≤ L) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : α → Vec n) {x z : Vec n} (hr : 0 ≤ r) (h : bounds x z r) :
    |extension p f L x - extension p f L z| ≤ L*r := by
  have h₁ := ext_one hL hf p hr h
  have h₂ := ext_one hL hf p hr (x:=z) (z:=x) fun i => (h i).symm
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem ext_equal (hL : 0 ≤ L) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hl : ∀ y z r, 0 ≤ r → bounds (p y) (p z) r → |f y - f z| ≤ L*r)
    (y : α) : extension p f L (p y) = f y := by
  apply le_antisymm
  · apply csInf_le ⟨0,lower hL hf p (p y)⟩
    exact Or.inr ⟨y,0,le_rfl,fun _ => ⟨0,by simp⟩,by simp⟩
  apply le_csInf (available _ _ _ _)
  rintro v (rfl|⟨z,r,hr,hz,rfl⟩)
  · exact (hf y).2
  linarith only [(abs_le.mp (hl y z r hr hz)).2]

theorem ext_smooth (hn : (n:ℝ) ≤ b) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (p : α → Vec n) :
    Smooth (extension p f (exp b)) b := by
  refine ⟨hn,ext_cap (exp_pos _).le hf p,?_,?_⟩
  · intro x z hx
    have h : bounds x z 0 := by
      intro i
      obtain ⟨a,ha⟩ := hx i
      exact ⟨a,by rw [ha]; simp⟩
    have hh := ext_distance (exp_pos b).le hf p le_rfl h
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
    exact hh
  intro x z r hr he
  apply ext_distance (exp_pos b).le hf p hr
  exact fun i => ⟨0,by simpa using he i⟩

end DM
end FourTerm
