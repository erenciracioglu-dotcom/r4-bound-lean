module

public import FourTermBound.DVFreezeSpaces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


open DK
variable {R : System d f}

open Pairs
abbrev Partners (n d k : ℕ) := Σ f : ℕ, Pairs n d k f

def listCost (b : ℝ) := b^1000

def Covered (J : Box) (b : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (s : Finset (Partners n A.d A.k)) (P : DI.Sample.Path n J.n) :=
  ∃ Q ∈ s, flexible J b (rowLevel b) A w Q.2 P

def Listed (J : Box) (R₀ : Rule (DI.Sample.Path n J.n))
    (b : ℝ) (A : DI.Item) (w : Pt n → ℝ) :=
  ∃ s : Finset (Partners n A.d A.k),
    (s.card:ℝ) ≤ exp (listCost b) ∧ (∀ Q ∈ s, (Q.1:ℝ) ≤ b^320) ∧
    exp (-(listCost b)) ≤ R₀.prob (Covered J b A w s)


variable {R₀ : Rule (DI.Sample.Path n J.n)}

lemma family_count (hb : 100 ≤ b) : listCost b+listCost b < rowLevel b := by
  have he : 10000*(b*listCost b) ≤ rowLevel b :=
    factor_cost (i:=1000) (j:=1500) hb (by decide)
  have hl : 0 < listCost b := by unfold listCost; positivity
  have hc := le_mul_of_one_le_left hl.le (show 1 ≤ b by linarith only [hb])
  linarith only [he,hl,hc]

lemma Listed.fix_partners (h : Listed J R₀ b A w) (hb : 100 ≤ b) :
    ∃ (f : ℕ) (Q : Pairs n A.d A.k f), (f:ℝ) ≤ b^320 ∧
      exp (-(rowLevel b)) ≤ R₀.prob (flexible J b (rowLevel b) A w Q) := by
  obtain ⟨s,hs,hd,hp⟩ := h
  have he : (s.card:ℝ)*exp (-(rowLevel b)) < R₀.prob (Covered J b A w s) := by
    apply lt_of_lt_of_le _ hp
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
    rw [← exp_add,exp_lt_exp]
    linarith only [family_count hb]
  obtain ⟨Q,hQ,hq⟩ := Rule.pigeonhole (s:=s) (fun Q => flexible J b (rowLevel b) A w Q.2)
    (fun _ _ hx => hx) he
  exact ⟨Q.1,Q.2,hd Q hQ,hq.le⟩

attribute [local irreducible] npowRec in
theorem Listed.fixed (h : Listed J R₀ b A w) (hb : 100 ≤ b) (hf : Data A.F b) :
    ∃ (f : ℕ) (Q : Pairs n A.d A.k f), (f:ℝ) ≤ b^400 ∧
      Q.Valid A.F.G (pairCost b) ∧ exp (-(pairCost b)) ≤ R₀.prob (paired J b (pairCost b) A w Q) := by
  obtain ⟨f,Q,hd,hq⟩ := h.fix_partners hb
  have hp : 1 ≤ b := by linarith only [hb]
  have hl : 1 ≤ rowLevel b := one_le_pow₀ hp
  have he : rowLevel b ≤ pairCost b := pow_le_pow_right₀ hp (by decide)
  obtain ⟨Q',hv,hm⟩ := freeze_spaces (Q:=Q) hl he (price_bound hb hf.horiz hf.central hd) hq
  exact ⟨f,Q',hd.trans (pow_le_pow_right₀ hp (by decide)),hv,hm⟩

def ListedInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      Listed J (rule I J.n U) b A w

theorem ListedInput.pair (h : ListedInput D) : PairInput D := by
  intro I J N U b hi hd hr w A hw hf hp
  exact (h I J N U b hi hd hr w A hw hf hp).fixed hr.large hf

end DH
end FourTerm
