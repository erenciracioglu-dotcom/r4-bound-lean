module

public import FourTermBound.DVSampleShared

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable {g : Orbit I.n A.d A.k} {S : Progressions J.n} {w : Pt I.n → ℝ} {u : ℝ}

def carried (A : Item) (g : Orbit n A.d A.k) (S : Progressions m) (w : Pt n → ℝ)
    (P : Path n m) := avg S.support fun y => w (site P y) * g.test A.F (site P y)

def Input (I : Box) (w : Pt I.n → ℝ) :=
  (∀ x, |w x| ≤ 1) ∧ ∀ x, x ∉ I.sites → w x = 0

/-- DH (1) to (2) on the unconstrained 32-direction sampler.
The site orbit and the slice must be fixed across the retained samples. -/
def Exchange (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (g : Orbit I.n A.d A.k) (S : Progressions J.n), Slice (b^200000) J S ∧
        exp (-(b^200000)) ≤ (rule I J.n U).prob
          (fun P => exp (-b)/4 ≤ carried A g S w P)

structure Settings (I J : Box) (N : ℕ) (U : Fin I.n → ℕ)
    (S : Progressions J.n) (b : ℝ) : Prop where
  dim : J.n = 32
  ambient : 0 < I.n ∧ (I.n:ℝ) ≤ b
  sides : ∀ j, J.H j ≤ N
  short : b^23 ≤ log N
  long : I.Long (3*log N)
  lo : ∀ i, exp (-b)*I.H i/N ≤ U i
  hi : ∀ i, (U i:ℝ) ≤ exp b*I.H i/N
  fits : S.support ⊆ J.sites
  step : (S.step:ℝ) ≤ exp b
  length : ∀ j, (N:ℝ)*exp (-b) ≤ S.len j

def against (I : Box) (f : Pt I.n → ℝ) (u : ℝ) := onBox I (fun x => f x-u)

/-- DF (1) to (2), specialized to nonnegative parameter axes. -/
def Scalar (D : ℕ) (c : ℝ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (S : Progressions J.n) (b : ℝ),
    (D:ℝ) ≤ b → Settings I J N U S b →
    ∀ (f : Pt I.n → ℝ) (A : Item) (g : Orbit I.n A.d A.k) (u : ℝ),
      (∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) → Data A.F b → exp (-b) ≤ u → u ≤ 2 →
      (∀ V : Progressions I.n, Slice (b^15) I V →
        A.score V (fun x => f x-u) g ≤ exp (-(b^15))) →
      (rule I J.n U).prob
        (fun P => exp (-b) < carried A g S (against I f ((1+c)*u)) P) ≤ exp (-b)

def scalarCost (b : ℝ) := 2*b^200000

lemma input (hc : 0 < c) (hc' : c ≤ 1/16) (hf : Sparse I f) :
    Input I (weight I f c) :=
  ⟨weight_cap hc hc' hf,fun _ hx => ite_eq_right hx⟩

lemma doubled (c : ℝ) (f : Pt I.n → ℝ) (A : Item) (g : Orbit I.n A.d A.k)
    (S : Progressions J.n) (P : Path I.n J.n) :
    carried A g S (against I f ((1+c)*baseline c (avg I.sites f))) P =
      2 * carried A g S (weight I f c) P := by
  rw [carried,carried,← avg.mul]
  apply avg.congr
  intro y _
  simp only [against,weight,onBox]
  split <;> ring

lemma grows (hb : 100 ≤ b) : b ≤ b^200000 :=
  le_self_pow₀ (by linarith only [hb]) (by decide)

lemma cost_grows (hb : 100 ≤ b) : b ≤ scalarCost b := by
  unfold scalarCost
  linarith only [grows hb,hb]

end DI.Sample
end FourTerm
