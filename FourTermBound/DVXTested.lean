module

public import FourTermBound.DVXTestPair
public import FourTermBound.DVXTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local

variable {n : ℕ}

/-- The test with no coordinates and the constant value one. -/
def Test.one : Test 0 0 where
  G := ⟨fun _ _ _ => 0,fun _ j => j.elim0⟩
  F _ _ := 1
  cap _ _ := ⟨zero_le_one,le_rfl⟩
  invariant _ _ _ _ := rfl

/-- The orbit with no coordinates. -/
def Orbit.nil (n : ℕ) : Orbit n 0 0 where
  X _ := 0
  Z _ := 0
  aff j := j.elim0
  quad j := j.elim0

/-- A function on the integer points is tested with horizontal dimension at
most `d`, central dimension at most `k`, coefficient bound `C` and
Lipschitz constant `L` if it is the value of a test of that size along an
orbit. The dimensions are bounded, not fixed, so that products of tested
functions are tested without any change of index types. -/
def Tested (n : ℕ) (f : Pt n → ℝ) (d k : ℕ) (C L : ℝ) : Prop :=
  ∃ (d' k' : ℕ) (F : Test d' k') (g : Orbit n d' k'), d' ≤ d ∧ k' ≤ k ∧ Shape F C L ∧
    ∀ x, g.test F x = f x

lemma Tested.one (n : ℕ) (C : ℝ) : Tested n (fun _ => 1) 0 0 C 0 :=
  ⟨0,0,Test.one,Orbit.nil n,le_rfl,le_rfl,⟨fun i => i.elim0,
    fun x y z w r _ _ _ _ _ _ _ => by
      show |(1:ℝ) - 1| ≤ 0 * r
      rw [sub_self,abs_zero,zero_mul]⟩,fun _ => rfl⟩

/-- A test with its data gives a tested function. -/
lemma Tested.of_data {d k : ℕ} {F : Test d k} {B : ℝ} (g : Orbit n d k) (h : Data F B)
    {f : Pt n → ℝ} (hv : ∀ x, g.test F x = f x) : Tested n f d k (exp B) (exp B) :=
  ⟨d,k,F,g,le_rfl,le_rfl,h.shape,hv⟩

lemma Tested.mono {f : Pt n → ℝ} {d k d' k' : ℕ} {C L L' : ℝ} (h : Tested n f d k C L)
    (hd : d ≤ d') (hk : k ≤ k') (hL : L ≤ L') : Tested n f d' k' C L' := by
  obtain ⟨a,b,F,g,ha,hb,hs,hv⟩ := h
  exact ⟨a,b,F,g,ha.trans hd,hb.trans hk,hs.mono le_rfl hL,hv⟩

lemma Tested.congr {f f' : Pt n → ℝ} {d k : ℕ} {C L : ℝ} (h : Tested n f d k C L)
    (he : ∀ x, f x = f' x) : Tested n f' d k C L := by
  obtain ⟨a,b,F,g,ha,hb,hs,hv⟩ := h
  exact ⟨a,b,F,g,ha,hb,hs,fun x => (hv x).trans (he x)⟩

/-- The product of two tested functions is tested: the dimensions and the
Lipschitz constants add. -/
lemma Tested.mul {f g : Pt n → ℝ} {d₁ k₁ d₂ k₂ : ℕ} {C L₁ L₂ : ℝ} (hC : 0 ≤ C)
    (h₁ : Tested n f d₁ k₁ C L₁) (h₂ : Tested n g d₂ k₂ C L₂) :
    Tested n (fun x => f x * g x) (d₁+d₂) (k₁+k₂) C (L₁+L₂) := by
  obtain ⟨a₁,b₁,F₁,g₁,ha₁,hb₁,hs₁,hv₁⟩ := h₁
  obtain ⟨a₂,b₂,F₂,g₂,ha₂,hb₂,hs₂,hv₂⟩ := h₂
  refine ⟨a₁+a₂,b₁+b₂,F₁.pair F₂,g₁.pair g₂,Nat.add_le_add ha₁ ha₂,Nat.add_le_add hb₁ hb₂,
    ?_,fun x => ?_⟩
  · have h := hs₁.pair hs₂ hC
    rwa [max_self] at h
  · rw [Orbit.pair_test,hv₁,hv₂]

/-- A finite product of tested functions is tested: the dimensions and the
Lipschitz constants are summed. -/
lemma Tested.prod {ι : Type} (S : Finset ι) (f : ι → Pt n → ℝ) (dj kj : ι → ℕ)
    (Lj : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ∈ S, Tested n (f j) (dj j) (kj j) C (Lj j)) :
    Tested n (fun x => ∏ j ∈ S, f j x) (∑ j ∈ S, dj j) (∑ j ∈ S, kj j) C (∑ j ∈ S, Lj j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    exact Tested.one n C
  | @insert a S ha ih =>
    have h1 := h a (mem_insert_self a S)
    have h2 := ih (fun j hj => h j (mem_insert_of_mem hj))
    have h3 := Tested.mul hC h1 h2
    simp only [prod_insert ha,sum_insert ha]
    exact h3

/-- A tested function read after an integer translation is tested with the
same sizes. -/
lemma Tested.shift {f : Pt n → ℝ} {d k : ℕ} {C L : ℝ} (h : Tested n f d k C L) (u : Pt n) :
    Tested n (fun x => f (x + u)) d k C L := by
  obtain ⟨a,b,F,g,ha,hb,hs,hv⟩ := h
  exact ⟨a,b,F,DX.shiftOrbit g u,ha,hb,hs,fun x => hv (x + u)⟩

/-- A tested function is the value of a test with data `B` as soon as `B`
bounds the dimensions and the logarithms of the two constants. -/
lemma Tested.data {f : Pt n → ℝ} {d k : ℕ} {C L B : ℝ} (h : Tested n f d k C L)
    (hB : 10 ≤ B) (hd : (d:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) (hC : C ≤ exp B) (hL : L ≤ exp B) :
    ∃ (d' k' : ℕ) (F : Test d' k') (g : Orbit n d' k'), d' ≤ d ∧ k' ≤ k ∧ Data F B ∧
      ∀ x, g.test F x = f x := by
  obtain ⟨a,b,F,g,ha,hb,hs,hv⟩ := h
  exact ⟨a,b,F,g,ha,hb,hs.data hB ((Nat.cast_le.mpr ha).trans hd)
    ((Nat.cast_le.mpr hb).trans hk) hC hL,hv⟩

end FourTerm
