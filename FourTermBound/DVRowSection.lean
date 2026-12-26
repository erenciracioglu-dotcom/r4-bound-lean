module

public import FourTermBound.DVParamBounds
public import FourTermBound.DVLinearRows
public import FourTermBound.DVPartnerPlane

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
abbrev Eqn (d f : ℕ) := Pt d × Pt f
abbrev System (d f : ℕ) := Finset (Eqn d f)

def vanishes (R : System d f) (x : Twin d f) :=
  ∀ p ∈ R, rowValue p.1 x.1 + rowValue p.2 x.2 = 0

def lowRows (R : System d f) (L : ℝ) :=
  ∀ p ∈ R, smallRow p.1 (exp L) ∧ smallRow p.2 (exp L)

structure Base (R : System d f) where
  S : Frame d
  other : Fin d → Pt f
  basis : Basis (R.image Prod.fst) S
  extra : ∀ i ∈ S.free, other i = 0
  equation : ∀ i, i ∉ S.free → (S.M i,other i) ∈ R

variable {R : System d f}

namespace Base
variable (A₀ : Base R)

theorem build (R : System d f) : Nonempty (Base R) := by
  obtain ⟨S,hS⟩ := Signal.Selection.select (R.image Prod.fst)
  have he (i : Fin d) : ∃ u : Pt f,
      (i ∈ S.free → u = 0) ∧ (i ∉ S.free → (S.M i,u) ∈ R) := by
    by_cases h : i ∈ S.free
    · exact ⟨0,fun _ => rfl,fun hh => False.elim (hh h)⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp (hS.uses.2 i h)
    exact ⟨p.2,fun hh => False.elim (h hh),fun _ => by rw [← he]; exact hp⟩
  choose u hu hv using he
  exact ⟨⟨S,u,hS,hu,hv⟩⟩

def sectionMap : Vec f →ₗ[ℝ] Vec d :=
  (inverse A₀.S).comp (linearRows (-A₀.other))

lemma target_good (hl : 0 ≤ L) (h : lowRows R L) : A₀.S.good L := by
  apply A₀.basis.uses.height hl
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact (h p hp).1

lemma other_good (h : lowRows R L) (i : Fin d) :
    smallRow ((-A₀.other) i) (exp L) := by
  intro j
  rw [Pi.neg_apply,Pi.neg_apply,Int.cast_neg,abs_neg]
  by_cases hi : i ∈ A₀.S.free
  · rw [A₀.extra i hi,Pi.zero_apply,Int.cast_zero,abs_zero]
    exact (exp_pos _).le
  exact (h _ (A₀.equation i hi)).2 j

lemma section_low (hd : (d:ℝ) ≤ L) (hf : (f:ℝ) ≤ L) (h : lowRows R L) :
    LowMap (Axes.solveCost d L+2*L) A₀.sectionMap :=
  (Axes.inverse_low A₀.S hd (A₀.target_good ((Nat.cast_nonneg _).trans hd) h)).comp
    (rows_low hf (A₀.other_good h))

lemma read (x : Vec f) (i : Fin d) :
    rowValue (A₀.S.M i) (A₀.sectionMap x) = -rowValue (A₀.other i) x := by
  rw [sectionMap,LinearMap.comp_apply,solves,linearRows_at]
  simp only [Pi.neg_apply,rowValue,Int.cast_neg,neg_mul,sum_neg_distrib]

end Base

end DH
end FourTerm
