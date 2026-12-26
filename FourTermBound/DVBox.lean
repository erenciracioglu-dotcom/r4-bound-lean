module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

abbrev Pt (n : ℕ) := Fin n → ℤ

/-- Integer box with origin zero. We allow the singleton empty product for intermediate cuts. -/
structure Box where
  n : ℕ
  H : Fin n → ℕ
  pos : ∀ i, 0 < H i

def Box.sites (I : Box) : Finset (Pt I.n) :=
  Fintype.piFinset fun i => Ico 0 (I.H i : ℤ)

lemma Box.mem (I : Box) (x : Pt I.n) :
    x ∈ I.sites ↔ ∀ i, 0 ≤ x i ∧ x i < I.H i := by
  simp [sites, Fintype.mem_piFinset]

lemma Box.origin (I : Box) : 0 ∈ I.sites := by
  rw [I.mem]
  intro i
  simp [I.pos i]

lemma Box.card_pos (I : Box) : 0 < I.sites.card := Finset.card_pos.mpr ⟨_, I.origin⟩

lemma Box.card (I : Box) : I.sites.card = ∏ i, I.H i := by
  simp [sites, Fintype.card_piFinset, Int.card_Ico]

def Box.volume (I : Box) : ℝ := log I.sites.card

def Box.Long (I : Box) (L : ℝ) : Prop := ∀ i, L ≤ log (I.H i)

/-- A bounded weight whose positive support on the box has no nonconstant progression of length four. -/
structure Sparse (I : Box) (f : Pt I.n → ℝ) : Prop where
  bounds : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1
  free : ∀ x u : Pt I.n, u ≠ 0 → ¬ ∀ i : ℕ, i < 4 →
      x + i • u ∈ I.sites ∧ 0 < f (x + i • u)

/-- Integer affine map defined on the ambient grid, injective on the source box. -/
structure Cut (I J : Box) where
  base : Pt J.n
  lin : Pt I.n →+ Pt J.n
  into : ∀ x ∈ I.sites, base + lin x ∈ J.sites
  inj : Set.InjOn (fun x => base + lin x) (I.sites : Set (Pt I.n))

def Cut.atPt {I J : Box} (u : Cut I J) (x : Pt I.n) := u.base + u.lin x

lemma Cut.sparse {I J : Box} (u : Cut I J) {f : Pt J.n → ℝ} (h : Sparse J f) :
    Sparse I (f ∘ u.atPt) := by
  constructor
  · intro x hx
    exact h.bounds _ (u.into x hx)
  · intro x v hv ha
    have hl : u.lin v ≠ 0 := by
      intro hz
      have h₀ : x ∈ I.sites := by simpa using (ha 0 (by decide)).1
      have h₁ : x + v ∈ I.sites := by simpa using (ha 1 (by decide)).1
      have he : x + v = x := u.inj h₁ h₀ (by simp [map_add, hz])
      exact hv (add_left_cancel (he.trans (add_zero x).symm))
    apply h.free (u.atPt x) (u.lin v) hl
    intro i hi
    have e : u.atPt (x + i • v) = u.atPt x + i • u.lin v := by
      simp only [atPt, map_add, map_nsmul, add_assoc]
    rw [← e]
    exact ⟨u.into _ (ha i hi).1, (ha i hi).2⟩

/-- Ordinary real polynomial of total degree at most two in the integer coordinates. -/
structure Quad (n : ℕ) where
  c : ℝ
  l : Fin n → ℝ
  q : Fin n → Fin n → ℝ

def Quad.eval {n : ℕ} (Q : Quad n) (x : Pt n) : ℝ :=
  Q.c + (∑ i, Q.l i * x i) + ∑ i, ∑ j, Q.q i j * x i * x j

def Near {n d : ℕ} (C : Fin d → Quad n) (x : Pt n) (w : ℝ) : Prop :=
  ∀ j, ∃ z : ℤ, |(C j).eval x - z| ≤ w

lemma Near.mono {n d : ℕ} {C : Fin d → Quad n} {x : Pt n} {w v : ℝ}
    (hw : Near C x w) (h : w ≤ v) : Near C x v := by
  intro j
  obtain ⟨z,hz⟩ := hw j
  exact ⟨z, hz.trans h⟩

def reward {n d : ℕ} (f : Pt n → ℝ) (C : Fin d → Quad n) (w v g : ℝ) (x : Pt n) : ℝ :=
  (if Near C x w then f x else 0) - (if Near C x v then g else 0)

def Score (I : Box) (f : Pt I.n → ℝ) {d : ℕ} (C : Fin d → Quad I.n)
    (w v g : ℝ) : Prop := 0 < ∑ x ∈ I.sites, reward f C w v g x

lemma Score.lt_one {I : Box} {f : Pt I.n → ℝ} {d : ℕ} {C : Fin d → Quad I.n}
    {w v g : ℝ} (hs : Score I f C w v g) (hf : Sparse I f) (hw : w ≤ v) : g < 1 := by
  by_contra! hg
  apply (not_le_of_gt hs)
  apply sum_nonpos
  intro x hx
  by_cases h : Near C x w
  · simpa [reward,h,h.mono hw] using (hf.bounds x hx).2.trans hg
  · simp only [reward, ite_eq_right h, zero_sub, neg_nonpos]
    split
    · exact le_trans zero_le_one hg
    · exact le_rfl

end FourTerm
