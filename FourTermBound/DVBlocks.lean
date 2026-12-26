module

public import FourTermBound.DVGroup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

/-- Independent uniform finite progressions in the original integer variables. -/
structure Progressions (n : ℕ) where
  step : ℕ
  positive : 0 < step
  base : Pt n
  len : Fin n → ℕ
  nonempty : ∀ i, 0 < len i

def Progressions.support {n : ℕ} (U : Progressions n) : Finset (Pt n) :=
  Fintype.piFinset fun i =>
    (Ico (0:ℤ) (U.len i:ℤ)).image (fun j => U.base i + U.step * j)

lemma Progressions.present {n : ℕ} (U : Progressions n) : U.support.Nonempty := by
  refine ⟨U.base,?_⟩
  rw [support,Fintype.mem_piFinset]
  exact fun i => mem_image.mpr ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast U.nonempty i⟩,by simp⟩

structure Blocks (n a l : ℕ) where
  index : Fin a × Fin (2*l+1) ≃ Fin n
  offset : Pt a

namespace Blocks
variable {n a l : ℕ} (R : Blocks n a l)

def r (i : Fin a) := R.index (i,0)
def x (i : Fin a) (j : Fin l) := R.index (i,⟨2*j.val+1,by omega⟩)
def y (i : Fin a) (j : Fin l) := R.index (i,⟨2*j.val+2,by omega⟩)

def products (t : Pt n) : Pt a :=
  fun i => R.offset i + t (R.r i) + ∑ j, t (R.x i j) * t (R.y i j)

lemma size (R : Blocks n a l) : a*(2*l+1) = n := by
  simpa using Fintype.card_congr R.index

def sample {d k : ℕ} (U : Progressions n) (F : Test d k) (g : Orbit n d k) :
    Smoothing.Sample (Pt n) a k :=
  ⟨U.support,U.present,R.products,g.translate F⟩

end Blocks

namespace DJ
variable {n a l d k : ℕ}

def Length (b N : ℝ) (h : ℕ) : Prop := N*exp (-b) ≤ h ∧ (h:ℝ) ≤ N*exp b

structure Input (C : ℕ) (b : ℝ) (R : Blocks n a l) (U : Progressions n)
    (F : Test d k) (N : Vec a) : Prop where
  threshold : (C:ℝ) ≤ b
  count : ((n+d+k+10:ℕ):ℝ) ≤ b
  pairs : C*a*(1+d) ≤ l
  data : Data F b
  scales : ∀ i, exp (b^200) ≤ N i
  step : (U.step:ℝ) ≤ exp b
  lin : ∀ i, Length b (N i ^ 2) (U.len (R.r i))
  paired : ∀ i j, Length b (N i) (U.len (R.x i j)) ∧ Length b (N i) (U.len (R.y i j))
  range : ∀ u ∈ U.support, ∀ i, |(R.products u i:ℝ)| ≤ exp (5*b)*N i^2

def Factors (b : ℝ) (N : Vec a) (M : Fin a → ℕ) : Prop :=
  ∀ i, exp (6*b) * N i^2 ≤ M i ∧ (M i:ℝ) ≤ exp (7*b) * N i^2

def squares (N : Vec a) : Vec a := fun i => N i^2

/-- DJ §1, simultaneous in the output vector and central translation. -/
def Comparison (C : ℕ) : Prop :=
  ∀ (n a l d k : ℕ) (b : ℝ) (R : Blocks n a l) (U : Progressions n)
    (F : Test d k) (g : Orbit n d k) (N : Vec a) (M : Fin a → ℕ),
    0 < a → 0 < l → Input C b R U F N → Factors b N M →
    ∃ (q : ℕ) (A : Fin k → Vec a), 0 < q ∧ (q:ℝ) ≤ exp (b^150) ∧
      Smoothing.ShiftEstimate (R.sample U F g) ((∏ i, M i : ℕ):ℝ)
        (squares N) (exp (-(b^151))) q A (exp (-b))

variable {C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
    {F : Test d k} {N : Vec a}

lemma factors (h : Input C b R U F N) : ∃ M, Factors b N M := by
  refine ⟨fun i => ⌈exp (6*b)*N i^2⌉₊,fun i => ⟨Nat.le_ceil _,?_⟩⟩
  have h₁ : 1 ≤ N i := (one_le_exp (by positivity : 0 ≤ b^200)).trans (h.scales i)
  have h₂ : 1 ≤ exp (6*b) := one_le_exp (by linarith only [h.data.large])
  have h₃ : 1 ≤ exp (6*b)*N i^2 := one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁)
  apply (Nat.ceil_lt_add_one (show 0 ≤ exp (6*b)*N i^2 by positivity)).le.trans
  rw [show 7*b = b+6*b by ring,exp_add,mul_assoc]
  have h₄ : 2 ≤ exp b := by linarith only [add_one_le_exp b,h.data.large]
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans h₃)]

lemma mass_le {M : Fin a → ℕ} (h : Input C b R U F N) (hm : Factors b N M) :
    Smoothing.massFactor (squares N) ≤ ((∏ i, M i : ℕ):ℝ) := by
  rw [Nat.cast_prod]
  exact Smoothing.prod_mono univ _ _ (fun i => sq_nonneg (N i))
    fun i => (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp
      (by linarith only [h.data.large] : 0 ≤ 6*b))).trans (hm i).1

lemma empty {α : Type} (B : Smoothing.Sample α 0 k) (S : Vec 0) (b : ℝ) :
    Smoothing.ShiftEstimate B (Smoothing.massFactor S) S (exp (-(b^151))) 1 0 (exp (-b)) := by
  intro z Z h _
  have e : h = 0 := Subsingleton.elim _ _
  have eh : Smoothing.action (0 : Fin k → Vec 0) h = 0 := by
    ext j
    simp [Smoothing.action]
  rw [eh,e,add_zero,add_zero,sub_self,abs_zero]
  exact (exp_pos _).le

theorem Comparison.use (dj : Comparison C) (hl : 0 < l)
    (h : Input C b R U F N) (g : Orbit n d k) :
    ∃ (q : ℕ) (A : Fin k → Vec a), 0 < q ∧ log q ≤ b^150 ∧
      Smoothing.ShiftEstimate (R.sample U F g) (Smoothing.massFactor (squares N))
        (squares N) (exp (-(b^151))) q A (exp (-b)) := by
  rcases Nat.eq_zero_or_pos a with he|ha
  · subst a
    exact ⟨1,0,by decide,by simp; positivity,empty _ _ _⟩
  obtain ⟨M,hm⟩ := factors h
  obtain ⟨q,A,hq,hq',hs⟩ := dj _ _ _ _ _ _ _ _ _ _ _ _ ha hl h hm
  exact ⟨q,A,hq,(log_le_iff_le_exp (by positivity : 0 < (q:ℝ))).mpr hq',
    hs.shrink (prod_nonneg fun _ _ => sq_nonneg _) (mass_le h hm)⟩

end DJ
end FourTerm
