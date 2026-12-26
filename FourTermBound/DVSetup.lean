module

public import FourTermBound.DVDT
public import FourTermBound.DVSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing Local
attribute [local irreducible] B T P

namespace DT

/-- Common data for the forecast before selecting the auxiliary labels.
The large and small actual axes are the components of one physical slice. -/
structure Setup (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) (d₀ k₀ : ℕ) where
  b : Vec d
  μ : ℝ
  a : ℕ
  n : ℕ
  h : ℕ
  s : ℕ
  R : Blocks n a (pairs p)
  V : Progressions n
  N : Vec a
  L : Blocks s h (pairs p)
  J : Progressions s
  M : Vec h
  F : Test d₀ k₀
  H : Fin a → Pt d
  e : Fin a → Vec d → ℝ
  A : Fin h → Pt d
  e' : Fin h → Vec d → ℝ
  count : a+h ≤ d
  big : Slice (B p) (T p) R V N
  above : ∀ i, exp (B p^100000) < N i^2
  small : Slice (B p) (T p) L J M
  below : ∀ i, M i^2 ≤ exp (B p^100000)
  step : J.step = V.step
  data : Data F (B p)
  coord : Coordinates I (chartPolys U (idCut I) b) H (DJ.squares N) e (chartWidth (B p) w)
  lip : ∀ i, Lip (e i) (dtLip (B p))
  coord' : Coordinates I (chartPolys U (idCut I) b) A (DJ.squares M) e' (chartWidth (B p) w)
  lip' : ∀ i, Lip (e' i) (dtLip (B p))
  mass : exp (-P p/2) ≤ μ
  upper : avg I.sites (fun i => indicator
    (block (value (chartPolys U (idCut I) b) i) (chartWidth (B p) w))) ≤ μ*exp (B p^5)

namespace Setup
variable {p d d₀ k₀ : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} (S : Setup p w U d₀ k₀)

lemma inputs : S.n+S.s ≤ d*(2*pairs p+1) := by
  rw [← S.R.size,← S.L.size,← add_mul]
  exact Nat.mul_le_mul_right _ S.count

def chart (i : Pt I.n) := value (chartPolys U (idCut I) S.b) i

def beta (i : Pt I.n) := integers (S.chart i)

def localArg (i : Pt I.n) := arg (S.chart i) (chartWidth (B p) w)

def active (i : Pt I.n) := block (S.chart i) (chartWidth (B p) w)

def weight (i : Pt I.n) (u : Pt S.s) (z : Pt S.n) (a : ℝ) : ℝ :=
  massFactor (DJ.squares S.M) * (if S.L.products u = linear S.A (S.beta i) then
    massFactor (DJ.squares S.N) * (if S.R.products z = linear S.H (S.beta i) then a else 0)
    else 0)

def field (f : Pt I.n → ℝ) (W : Vec I.n → Vec d → ℝ) (D : Fin k₀ → Vec d)
    (G : Pt S.s → Joint I.n S.n d₀ k₀) (i : Pt I.n) (u : Pt S.s) (z : Pt S.n) :=
  if S.active i then W (normalized I i) (S.localArg i) *
    (f i * S.weight i u z ((G u).atXY S.F i z (action D (S.beta i)))) else 0

lemma μ_pos : 0 < S.μ := (exp_pos _).trans_le S.mass

lemma weight_mean (i : Pt I.n) (J : Progressions S.s) (V : Progressions S.n)
    (f : Pt S.s → Pt S.n → ℝ) :
    avg J.support (fun u => avg V.support fun z => S.weight i u z (f u z)) =
      S.L.observe J (DJ.squares S.M) (linear S.A (S.beta i)) (fun u =>
        S.R.observe V (DJ.squares S.N) (linear S.H (S.beta i)) (f u)) := by
  rw [Blocks.observe,← avg.mul]
  apply avg.congr
  intro u _
  unfold weight
  rw [avg.mul,avg.split]
  simp only [avg.mul,avg.const V.present,Blocks.observe]

lemma field_mean (f : Pt I.n → ℝ) (W : Vec I.n → Vec d → ℝ) (D : Fin k₀ → Vec d)
    (G : Pt S.s → Joint I.n S.n d₀ k₀) (J : Progressions S.s) (V : Progressions S.n)
    (m : ℕ) (r : Pt I.n) (t : Pt d) (i : Pt I.n) :
    (if Matches m i r ∧ Matches m (S.beta i) t then
        avg J.support (fun u => avg V.support (S.field f W D G i u)) else 0) =
      dtTerm W D S.H (DJ.squares S.N) S.R V S.A (DJ.squares S.M) S.L J S.F G m r t
        (chartWidth (B p) w) (S.chart i) i (normalized I i) (f i) := by
  unfold field
  simp only [avg.split,avg.const V.present,avg.const J.present]
  by_cases ha : S.active i
  · simp only [ha,ite_true,avg.mul]
    rw [weight_mean S i J V (fun u z => (G u).atXY S.F i z (action D (S.beta i)))]
    unfold active at ha
    by_cases he : Matches m i r ∧ Matches m (integers (S.chart i)) t <;>
      simp only [dtTerm,ha,true_and,beta,localArg,he,ite_true,ite_false]
  · unfold active at ha
    simp [dtTerm,active,ha]

end Setup
end DT
end FourTerm
