module

public import FourTermBound.DVFreeze
public import FourTermBound.DVLate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


/-- A common kernel of at most d integral rows. Unused equations may be padded with zeros. -/
structure Kernel (d : ℕ) where
  rows : Fin d → Fin d → ℤ

def rowValue {d : ℕ} (b : Fin d → ℤ) (z : Fin d → ℝ) : ℝ :=
  ∑ i, b i * z i

def Kernel.mem {d : ℕ} (W : Kernel d) (z : Fin d → ℝ) : Prop :=
  ∀ j, rowValue (W.rows j) z = 0

def smallRow {d : ℕ} (b : Fin d → ℤ) (R : ℝ) := ∀ i, |(b i:ℝ)| ≤ R

def Kernel.height {d : ℕ} (W : Kernel d) (R : ℝ) := ∀ j, smallRow (W.rows j) R

/-- Unordered quadratic coefficient, with the diagonal taken once. -/
def Quad.coeff {n : ℕ} (Q : Quad n) (i j : Fin n) : ℝ :=
  if i = j then Q.q i j else Q.q i j + Q.q j i

def Quad.minus {n : ℕ} (Q : Quad n) (a : ℝ) : Quad n := ⟨Q.c-a,Q.l,Q.q⟩

@[simp] lemma Quad.minus_eval {n : ℕ} (Q : Quad n) (a : ℝ) (x : Pt n) :
    (Q.minus a).eval x = Q.eval x - a := by
  unfold minus eval
  ring

structure Fiber (I : Box) (d : ℕ) where
  W : Kernel d
  C : Fin d → Quad I.n
  ctr : Fin d → ℝ

variable {I : Box} {d : ℕ}

def Fiber.centered (U : Fiber I d) (j : Fin d) := (U.C j).minus (U.ctr j)

def Fiber.slow (U : Fiber I d) (b : Fin d → ℤ) (R : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ R ∧ ∀ i j : Fin I.n, i ≤ j → ∃ a : ℤ,
    |rowValue b (fun k => (U.C k).coeff i j) - (a:ℝ)/q| ≤ R / (I.H i * (I.H j:ℝ))

structure Ranked (U : Fiber I d) (R : ℝ) : Prop where
  height : U.W.height R
  inside : ∀ x : Pt I.n, U.W.mem (fun i => (U.C i).eval x)
  test : ∀ b, smallRow b R → (∃ z, U.W.mem z ∧ rowValue b z ≠ 0) → ¬ U.slow b R

def inner (γ w : ℝ) := (1+γ/4)*w
def outer (γ w : ℝ) := (1+3*γ/4)*w

structure DKInput (C : ℕ) (b k γ δ w g : ℝ) (I : Box)
    (f : Pt I.n → ℝ) {d : ℕ} (A : Fin d → Quad I.n) : Prop where
  threshold : (C:ℝ) ≤ b
  dim : 0 < I.n
  count : ((I.n+d:ℕ):ℝ) ≤ b
  width : exp (-b) ≤ w
  narrow : w ≤ 1/100
  gapLo : exp (-b) ≤ γ
  gapHi : γ ≤ 1/4
  discLo : exp (-b) ≤ δ
  discHi : δ ≤ 1/4
  targetLo : exp (-b) ≤ g
  targetHi : g ≤ 1
  cost : b^30 ≤ k
  long : I.Long (k^10)
  size : k^14 ≤ I.volume
  bounds : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1
  positive : Score I f A w ((1+γ)*w) g

structure DKResult (k γ δ w g : ℝ) (I : Box) (f : Pt I.n → ℝ)
    {J : Box} (u : Cut J I) {d : ℕ} (U : Fiber J d) : Prop where
  dim : 0 < J.n
  count : J.n ≤ I.n+d
  large : I.volume-k^13 ≤ J.volume
  long : J.Long (k^10)
  rank : Ranked U (exp k)
  score : Score J (f ∘ u.atPt) U.centered (inner γ w) (outer γ w) ((1-δ)*g)

/-- DK §3, using an absolute lower threshold for DK's input bound. -/
def Preparation (C : ℕ) : Prop :=
  ∀ (b k γ δ w g : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (A : Fin d → Quad I.n),
    DKInput C b k γ δ w g I f A →
    ∃ (J : Box) (u : Cut J I) (U : Fiber J d), DKResult k γ δ w g I f u U

lemma Score.relax {f : Pt I.n → ℝ} {A : Fin d → Quad I.n}
    {w v g w' v' g' : ℝ} (h : Score I f A w v g)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x) (hg : 0 ≤ g) (hw : w ≤ w') (hv : v' ≤ v)
    (hg' : g' ≤ g) : Score I f A w' v' g' := by
  apply lt_of_lt_of_le h
  refine sum_le_sum fun x hx => sub_le_sub ?_ ?_
  · by_cases he : Near A x w
    · simp [he,he.mono hw]
    · rw [ite_eq_right he]
      split; exacts [hf x hx,le_rfl]
  · by_cases he : Near A x v'
    · simpa only [ite_eq_left he,ite_eq_left (he.mono hv)] using hg'
    · rw [ite_eq_right he]
      split; exacts [hg,le_rfl]

def idCut (I : Box) : Cut I I where
  base := 0
  lin := AddMonoidHom.id _
  into := by simp
  inj := by
    intro x _ y _ h
    simpa using h

@[simp] theorem idCut_at (I : Box) (x : Pt I.n) : (idCut I).atPt x = x := zero_add _

def Fiber.full (I : Box) (A : Fin d → Quad I.n) : Fiber I d := ⟨⟨0⟩,A,0⟩

@[simp] lemma Fiber.full_center (A : Fin d → Quad I.n) : (Fiber.full I A).centered = A := by
  funext i
  simp [full, centered, Quad.minus]

lemma DKInput.already {C : ℕ} {b k γ δ w g : ℝ} {f : Pt I.n → ℝ}
    {A : Fin d → Quad I.n} (h : DKInput C b k γ δ w g I f A)
    (hr : Ranked (Fiber.full I A) (exp k)) :
    DKResult k γ δ w g I f (idCut I) (Fiber.full I A) := by
  have hg := (exp_pos _).trans_le h.targetLo
  have hw := (exp_pos _).trans_le h.width
  have hγ := (exp_pos _).trans_le h.gapLo
  have hδ := (exp_pos _).trans_le h.discLo
  have hk := le_trans (by positivity : 0 ≤ b^30) h.cost
  refine ⟨h.dim, Nat.le_add_right _ _, sub_le_self _ (by positivity), h.long, hr, ?_⟩
  simp only [Function.comp_def, idCut_at, Fiber.full_center]
  apply h.positive.relax (fun x hx => (h.bounds x hx).1) hg.le
  · unfold inner
    nlinarith only [mul_pos hγ hw]
  · unfold outer
    nlinarith only [mul_pos hγ hw]
  · nlinarith only [mul_pos hδ hg]

lemma rank_empty (U : Fiber I 0) (R : ℝ) : Ranked U R := by
  refine ⟨fun i => Fin.elim0 i, fun _ i => Fin.elim0 i, ?_⟩
  rintro b _ ⟨z,_,hne⟩
  exact (hne (by simp [rowValue])).elim

lemma DKInput.empty {C : ℕ} {b k γ δ w g : ℝ} {f : Pt I.n → ℝ}
    {A : Fin 0 → Quad I.n} (h : DKInput C b k γ δ w g I f A) :
    ∃ (J : Box) (u : Cut J I) (U : Fiber J 0), DKResult k γ δ w g I f u U :=
  ⟨_,_,_,h.already (rank_empty _ _)⟩

end FourTerm
