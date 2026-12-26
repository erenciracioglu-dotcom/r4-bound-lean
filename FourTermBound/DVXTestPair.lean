module

public import FourTermBound.DVGroup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local

variable {n d₁ d₂ k₁ k₂ : ℕ}

/-- The first block of a vector indexed by a sum. -/
def lo {a b : ℕ} {α : Type} (x : Fin (a+b) → α) : Fin a → α := fun i => x (Fin.castAdd b i)

/-- The second block of a vector indexed by a sum. -/
def hi {a b : ℕ} {α : Type} (x : Fin (a+b) → α) : Fin b → α := fun i => x (Fin.natAdd a i)

lemma lo_append {a b : ℕ} {α : Type} (u : Fin a → α) (v : Fin b → α) :
    lo (Fin.append u v) = u := funext fun i => Fin.append_left _ _ i

lemma hi_append {a b : ℕ} {α : Type} (u : Fin a → α) (v : Fin b → α) :
    hi (Fin.append u v) = v := funext fun i => Fin.append_right _ _ i

/-- The coefficients of the product of two group laws: the two blocks do
not interact. -/
def pairΩ (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) (j : Fin (k₁+k₂)) (i l : Fin (d₁+d₂)) : ℤ :=
  Fin.addCases
    (fun j₁ => Fin.addCases
      (fun i₁ => Fin.addCases (fun l₁ => G₁.Ω j₁ i₁ l₁) (fun _ => 0) l) (fun _ => 0) i)
    (fun j₂ => Fin.addCases (fun _ => 0)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun l₂ => G₂.Ω j₂ i₂ l₂) l) i) j

lemma pair_left (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) (j : Fin k₁) (x y : Vec (d₁+d₂)) :
    ∑ i, ∑ l, (pairΩ G₁ G₂ (Fin.castAdd k₂ j) i l : ℝ) * x i * y l =
      ∑ i, ∑ l, (G₁.Ω j i l : ℝ) * lo x i * lo y l := by
  simp only [pairΩ,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_add,Int.cast_zero,
    zero_mul,sum_const_zero,add_zero,lo]

lemma pair_right (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) (j : Fin k₂) (x y : Vec (d₁+d₂)) :
    ∑ i, ∑ l, (pairΩ G₁ G₂ (Fin.natAdd k₁ j) i l : ℝ) * x i * y l =
      ∑ i, ∑ l, (G₂.Ω j i l : ℝ) * hi x i * hi y l := by
  simp only [pairΩ,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_add,Int.cast_zero,
    zero_mul,sum_const_zero,zero_add,hi]

/-- The product of two group laws. -/
def Law.pair (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) : Law (d₁+d₂) (k₁+k₂) where
  Ω := pairΩ G₁ G₂
  alternating x j := by
    cases j using Fin.addCases with
    | left j₁ =>
      rw [pair_left]
      exact G₁.alternating (lo x) j₁
    | right j₂ =>
      rw [pair_right]
      exact G₂.alternating (hi x) j₂

lemma Law.pair_lo (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) (x y : Vec (d₁+d₂)) :
    lo ((G₁.pair G₂).cross x y) = G₁.cross (lo x) (lo y) :=
  funext fun j => pair_left G₁ G₂ j x y

lemma Law.pair_hi (G₁ : Law d₁ k₁) (G₂ : Law d₂ k₂) (x y : Vec (d₁+d₂)) :
    hi ((G₁.pair G₂).cross x y) = G₂.cross (hi x) (hi y) :=
  funext fun j => pair_right G₁ G₂ j x y

/-- The product of two tests: the product of the two functions, each read
on its own block of coordinates. -/
def Test.pair (F₁ : Test d₁ k₁) (F₂ : Test d₂ k₂) : Test (d₁+d₂) (k₁+k₂) where
  G := F₁.G.pair F₂.G
  F x z := F₁.F (lo x) (lo z) * F₂.F (hi x) (hi z)
  cap x z := ⟨mul_nonneg (F₁.cap _ _).1 (F₂.cap _ _).1,
    (mul_le_mul (F₁.cap _ _).2 (F₂.cap _ _).2 (F₂.cap _ _).1 zero_le_one).trans_eq (mul_one 1)⟩
  invariant x z b c := by
    have e1 : lo (z + asReal c + (F₁.G.pair F₂.G).cross x (asReal b)) =
        lo z + asReal (lo c) + F₁.G.cross (lo x) (asReal (lo b)) := by
      have h := Law.pair_lo F₁.G F₂.G x (asReal b)
      funext j
      exact congrArg (fun t => z (Fin.castAdd k₂ j) + (c (Fin.castAdd k₂ j):ℝ) + t)
        (congrFun h j)
    have e2 : hi (z + asReal c + (F₁.G.pair F₂.G).cross x (asReal b)) =
        hi z + asReal (hi c) + F₂.G.cross (hi x) (asReal (hi b)) := by
      have h := Law.pair_hi F₁.G F₂.G x (asReal b)
      funext j
      exact congrArg (fun t => z (Fin.natAdd k₁ j) + (c (Fin.natAdd k₁ j):ℝ) + t)
        (congrFun h j)
    show F₁.F (lo (x + asReal b)) (lo (z + asReal c + (F₁.G.pair F₂.G).cross x (asReal b))) *
      F₂.F (hi (x + asReal b)) (hi (z + asReal c + (F₁.G.pair F₂.G).cross x (asReal b))) =
      F₁.F (lo x) (lo z) * F₂.F (hi x) (hi z)
    rw [e1,e2]
    exact congrArg₂ (fun s t : ℝ => s * t) (F₁.invariant (lo x) (lo z) (lo b) (lo c))
      (F₂.invariant (hi x) (hi z) (hi b) (hi c))

/-- The size of a test without its dimensions: a bound for the
coefficients of the law and a Lipschitz constant on the box of side 10. -/
structure Shape {d k : ℕ} (F : Test d k) (C L : ℝ) : Prop where
  coeff : ∀ i j l, |(F.G.Ω i j l:ℝ)| ≤ C
  lip : ∀ x y z w r, 0 ≤ r → Bounded x 10 → Bounded y 10 → Bounded z 10 →
    Bounded w 10 → Bounded (x-y) r → Bounded (z-w) r →
      |F.F x z - F.F y w| ≤ L * r

lemma Data.shape {d k : ℕ} {F : Test d k} {B : ℝ} (h : Data F B) :
    Shape F (exp B) (exp B) := ⟨h.coeff,h.lip⟩

lemma Shape.data {d k : ℕ} {F : Test d k} {B C L : ℝ} (h : Shape F C L)
    (hB : 10 ≤ B) (hd : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) (hC : C ≤ exp B) (hL : L ≤ exp B) :
    Data F B :=
  ⟨hB,hd,hk,fun i j l => (h.coeff i j l).trans hC,fun x y z w r hr hx hy hz hw hxy hzw =>
    (h.lip x y z w r hr hx hy hz hw hxy hzw).trans (mul_le_mul_of_nonneg_right hL hr)⟩

lemma Shape.mono {d k : ℕ} {F : Test d k} {C L C' L' : ℝ} (h : Shape F C L)
    (hC : C ≤ C') (hL : L ≤ L') : Shape F C' L' :=
  ⟨fun i j l => (h.coeff i j l).trans hC,fun x y z w r hr hx hy hz hw hxy hzw =>
    (h.lip x y z w r hr hx hy hz hw hxy hzw).trans (mul_le_mul_of_nonneg_right hL hr)⟩

lemma pair_change {a a' c c' s t : ℝ} (ha : 0 ≤ a') (ha' : a' ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h1 : |a-a'| ≤ s) (h2 : |c-c'| ≤ t) : |a*c - a'*c'| ≤ s+t := by
  have e : a*c - a'*c' = (a-a')*c + a'*(c-c') := by ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg ha]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc').trans h1)
    ((mul_le_of_le_one_left (abs_nonneg _) ha').trans h2)

/-- The shape of a product of two tests: the larger coefficient bound and
the sum of the Lipschitz constants. -/
lemma Shape.pair {F₁ : Test d₁ k₁} {F₂ : Test d₂ k₂} {C₁ C₂ L₁ L₂ : ℝ}
    (h₁ : Shape F₁ C₁ L₁) (h₂ : Shape F₂ C₂ L₂) (hC : 0 ≤ C₁) :
    Shape (F₁.pair F₂) (max C₁ C₂) (L₁+L₂) where
  coeff j i l := by
    have h0 : |((0:ℤ):ℝ)| ≤ max C₁ C₂ := by
      rw [Int.cast_zero,abs_zero]
      exact hC.trans (le_max_left _ _)
    show |((pairΩ F₁.G F₂.G j i l : ℤ) : ℝ)| ≤ max C₁ C₂
    unfold pairΩ
    cases j using Fin.addCases with
    | left j₁ =>
      rw [Fin.addCases_left]
      cases i using Fin.addCases with
      | left i₁ =>
        rw [Fin.addCases_left]
        cases l using Fin.addCases with
        | left l₁ =>
          rw [Fin.addCases_left]
          exact (h₁.coeff j₁ i₁ l₁).trans (le_max_left _ _)
        | right l₂ =>
          rw [Fin.addCases_right]
          exact h0
      | right i₂ =>
        rw [Fin.addCases_right]
        exact h0
    | right j₂ =>
      rw [Fin.addCases_right]
      cases i using Fin.addCases with
      | left i₁ =>
        rw [Fin.addCases_left]
        exact h0
      | right i₂ =>
        rw [Fin.addCases_right]
        cases l using Fin.addCases with
        | left l₁ =>
          rw [Fin.addCases_left]
          exact h0
        | right l₂ =>
          rw [Fin.addCases_right]
          exact (h₂.coeff j₂ i₂ l₂).trans (le_max_right _ _)
  lip x y z w r hr hx hy hz hw hxy hzw := by
    have a1 := h₁.lip (lo x) (lo y) (lo z) (lo w) r hr (fun i => hx _) (fun i => hy _)
      (fun i => hz _) (fun i => hw _) (fun i => hxy _) (fun i => hzw _)
    have a2 := h₂.lip (hi x) (hi y) (hi z) (hi w) r hr (fun i => hx _) (fun i => hy _)
      (fun i => hz _) (fun i => hw _) (fun i => hxy _) (fun i => hzw _)
    rw [add_mul]
    exact pair_change (F₁.cap _ _).1 (F₁.cap _ _).2 (F₂.cap _ _).1 (F₂.cap _ _).2 a1 a2

/-- The product of two orbits. -/
def Orbit.pair (g₁ : Orbit n d₁ k₁) (g₂ : Orbit n d₂ k₂) : Orbit n (d₁+d₂) (k₁+k₂) where
  X x := Fin.append (g₁.X x) (g₂.X x)
  Z x := Fin.append (g₁.Z x) (g₂.Z x)
  aff i := by
    cases i using Fin.addCases
    · simpa only [Fin.append_left] using g₁.aff _
    · simpa only [Fin.append_right] using g₂.aff _
  quad i := by
    cases i using Fin.addCases
    · simpa only [Fin.append_left] using g₁.quad _
    · simpa only [Fin.append_right] using g₂.quad _

/-- The product of two tests along the product of two orbits is the
product of the two values. -/
lemma Orbit.pair_test (g₁ : Orbit n d₁ k₁) (g₂ : Orbit n d₂ k₂)
    (F₁ : Test d₁ k₁) (F₂ : Test d₂ k₂) (x : Pt n) :
    (g₁.pair g₂).test (F₁.pair F₂) x = g₁.test F₁ x * g₂.test F₂ x := by
  simp only [Orbit.test,Test.pair,Orbit.pair,lo_append,hi_append]

end FourTerm
