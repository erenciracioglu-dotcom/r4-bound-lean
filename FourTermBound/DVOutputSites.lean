module

public import FourTermBound.DVQuadraticFiber
public import FourTermBound.DVFromProjection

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

def readHeight (A : Chart p w U) (row : Pt d) (z : Pt I.n) := ∑ k, row k * height A z k

def integerWord (A : Chart p w U) (row : Pt d) (Z : Table I.n j) :=
  Series.extract (fun s => readHeight A row (site (I:=I) Z s))

def realWord (A : Chart p w U) (g : Vec d → ℝ) (Z : Table I.n j) (k : Pos j) :=
  ∑ s : Face j, (Series.sign k s:ℝ) * g (normalizedError A (site (I:=I) Z s))

def outputWord (A : Chart p w U) (i : Fin A.a) := realWord (j:=j) A (fun z => mat A.row z i)

def Move (A : Chart p w U) (Z Z' : Table I.n j) (r : ℝ) :=
  ∀ s : Face j, ∀ k, |normalizedError A (site (I:=I) Z s) k -
    normalizedError A (site (I:=I) Z' s) k| ≤ r

def Near (A : Chart p w U) (Z : Table I.n j) := ∀ s, here A (site (I:=I) Z s)
def Match (A : Chart p w U) (q : ℕ) (Z Z' : Table I.n j) :=
  ∀ s, matchesAt A q (site (I:=I) Z s) (site (I:=I) Z' s)

/-- Scales on the outputs counted by A.a. None denotes a W axis.
The other option carries the large-axis size S. -/
structure Kinds (A : Chart p w U) where
  kind : Fin A.a → Option ℝ
  size : ∀ i Y, kind i = some Y → (T p:ℝ)^1000 ≤ Y
  coordinate : ∀ i Y, kind i = some Y → ∀ z ∈ I.sites, here A z →
    mat A.row (normalizedError A z) i = (readHeight A (A.deck i) z:ℝ)/Y

lemma same_word (hm : Match A q Z Z') (row : Pt d) (k : Pos j) :
    (integerWord A row Z k:ZMod q) = integerWord A row Z' k := by
  simp only [integerWord,Series.extract,Int.cast_sum,Int.cast_mul,readHeight]
  apply sum_congr rfl
  intro s _
  simp only [(hm s).2]

lemma large_word (G : Kinds A) (hy : G.kind i = some Y) (hz : Z ∈ siteCubes I j) (hn : Near A Z) :
    outputWord A i Z = FiberSum.target Y (integerWord A (A.deck i) Z) := by
  funext k
  simp only [outputWord,realWord,FiberSum.target,integerWord,Series.extract,Int.cast_sum,
    Int.cast_mul,Finset.sum_div]
  apply sum_congr rfl
  intro s _
  rw [G.coordinate i Y hy _ (site_mem hz s) (hn s),mul_div_assoc]

lemma real_word_lip {g : Vec d → ℝ} (hj : j ≤ 3) (hg : Lip g (exp (B p^10)))
    (hr : 0 ≤ r) (hm : Move A Z Z' r) (k : Pos j) :
    |realWord A g Z k-realWord A g Z' k| ≤ 32*exp (B p^10)*r := by
  rw [realWord,realWord,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _s : Face j, 4*(exp (B p^10)*r))
  · apply sum_le_sum
    intro s _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (Series.sign_bound _ _) (hg _ _ r hr (hm s)) (abs_nonneg _) (by norm_num)
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hh : (Fintype.card (Face j):ℝ) ≤ 8 := by
    exact_mod_cast (show Fintype.card (Face j) ≤ 8 by interval_cases j <;> decide)
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
  ring

end LiftLaw
end DN
end FourTerm
