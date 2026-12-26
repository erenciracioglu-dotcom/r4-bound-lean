module

public import FourTermBound.DVMask

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local

/-- The group convention of DE §1. The horizontal and central dimensions are d and k.
Integer coefficients give the indicated subgroup of integral coordinates. -/
structure Law (d k : ℕ) where
  Ω : Fin k → Fin d → Fin d → ℤ
  alternating : ∀ (x : Vec d) (j : Fin k),
     ∑ i, ∑ l, (Ω j i l : ℝ) * x i * x l = 0

def Law.cross {d k : ℕ} (G : Law d k) (x y : Vec d) : Vec k :=
  fun j => ∑ i, ∑ l, (G.Ω j i l : ℝ) * x i * y l

def Law.prod {d k : ℕ} (G : Law d k) (x y : Vec d × Vec k) : Vec d × Vec k :=
  (x.1+y.1,x.2+y.2+G.cross x.1 y.1)

def asReal {d : ℕ} (b : Pt d) : Vec d := fun i => b i

structure Test (d k : ℕ) where
  G : Law d k
  F : Vec d → Vec k → ℝ
  cap : ∀ x z, 0 ≤ F x z ∧ F x z ≤ 1
  invariant : ∀ x z b c,
    F (x+asReal b) (z+asReal c+G.cross x (asReal b)) = F x z

def Bounded {d : ℕ} (v : Vec d) (r : ℝ) := ∀ i, |v i| ≤ r

structure Data {d k : ℕ} (F : Test d k) (B : ℝ) : Prop where
  large : 10 ≤ B
  horiz : (d:ℝ) ≤ B
  central : (k:ℝ) ≤ B
  coeff : ∀ i j l, |(F.G.Ω i j l:ℝ)| ≤ exp B
  lip : ∀ x y z w r, 0 ≤ r → Bounded x 10 → Bounded y 10 → Bounded z 10 →
    Bounded w 10 → Bounded (x-y) r → Bounded (z-w) r →
      |F.F x z - F.F y w| ≤ exp B * r

def Affine {n : ℕ} (f : Pt n → ℝ) := ∃ b a, f = form b a

structure Orbit (n d k : ℕ) where
  X : Pt n → Vec d
  Z : Pt n → Vec k
  aff : ∀ j, Affine fun x => X x j
  quad : ∀ j, Quadratic fun x => Z x j

variable {n d k : ℕ} {F : Test d k} {B : ℝ}

def Orbit.test (g : Orbit n d k) (F : Test d k) (x : Pt n) := F.F (g.X x) (g.Z x)
def Orbit.translate (g : Orbit n d k) (F : Test d k) (x : Pt n) (z : Vec k) :=
  F.F (g.X x) (g.Z x+z)

lemma Law.cross_zero (G : Law d k) (x : Vec d) : G.cross x 0 = 0 := by
  ext j
  simp [cross]

lemma asReal_zero (d : ℕ) : asReal (0 : Pt d) = 0 := by ext; simp [asReal]

lemma Test.periodic (F : Test d k) (x : Vec d) : Periodic (F.F x) := by
  intro y z h
  choose a ha using h
  have he : y = z+asReal a := by
    ext j
    exact sub_eq_iff_eq_add'.mp (ha j)
  rw [he]
  simpa only [asReal_zero,add_zero,Law.cross_zero] using F.invariant x z 0 a

lemma floor_reduce (x : Vec d) : ∃ b, Bounded (x+asReal b) 1 := by
  refine ⟨fun i => -⌊x i⌋,fun i => ?_⟩
  simp only [Pi.add_apply,asReal,Int.cast_neg,← sub_eq_add_neg]
  exact (abs_of_nonneg (Int.fract_nonneg (x i))).trans_le (Int.fract_lt_one _).le

lemma central_pair (G : Law d k) (x : Vec d) (z w : Vec k) (b : Pt d)
    (h : Bounded (z-w) 1) :
    ∃ c : Pt k, Bounded (z+asReal c+G.cross x (asReal b)) 10 ∧
      Bounded (w+asReal c+G.cross x (asReal b)) 10 := by
  obtain ⟨c,hc⟩ := floor_reduce (z+G.cross x (asReal b))
  refine ⟨c,fun i => ?_,fun i => ?_⟩
  · rw [add_right_comm]
    exact (hc i).trans (by norm_num)
  · have h₁ := abs_le.mp (hc i)
    have h₂ := abs_le.mp (h i)
    simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂ ⊢
    rw [abs_le]
    constructor <;> linarith

theorem Data.vertical (h : Data F B) (x : Vec d) : Lip (F.F x) (exp B) := by
  intro z w r hr hw
  by_cases small : r ≤ 1
  · obtain ⟨b,hb⟩ := floor_reduce x
    have hz : Bounded (z-w) 1 := fun i => (hw i).trans small
    obtain ⟨c,hc,hc'⟩ := central_pair F.G x z w b hz
    have hb' : Bounded (x+asReal b) 10 := fun i => (hb i).trans (by norm_num)
    rw [← F.invariant x z b c, ← F.invariant x w b c]
    apply h.lip _ _ _ _ _ hr hb' hb' hc hc'
    · intro i
      simpa using hr
    · rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      exact hw
  · have h₀ : 1 ≤ exp B := one_le_exp (by linarith only [h.large])
    apply le_trans _ (one_le_mul_of_one_le_of_one_le h₀ (le_of_not_ge small))
    rw [abs_le]
    constructor <;> linarith only [(F.cap x z).1,(F.cap x z).2,(F.cap x w).1,(F.cap x w).2]

theorem Data.test_bounds (h : Data F B) (g : Orbit n d k) (u : Pt n) :
    Smoothing.TestBounds (g.translate F u) (exp B) := by
  refine ⟨fun z => F.cap _ _,?_,?_⟩
  · intro z w hz
    apply F.periodic
    simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using hz
  · intro z w r hr he
    apply h.vertical _ _ _ _ hr
    simpa only [Pi.add_apply,add_sub_add_left_eq_sub] using he

end FourTerm
