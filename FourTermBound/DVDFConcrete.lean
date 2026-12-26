module

public import FourTermBound.DVDFRealRows
public import FourTermBound.DVDFPeriodRange
public import FourTermBound.DVDFArithmetic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

open DI.Sample
variable [Fintype β] {U : Fin n → ℕ} {S : Progressions m} {M : Finset ℕ}
  {φ : Slopes n m → Pt n → ℝ}


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

abbrev Index (B : ℝ) := ↥(labels (ceiling B))
abbrev radix (B : ℝ) := powers (ceiling B)
abbrev list (B : ℝ) := periods (radix B) B

lemma choose_family (hb : 100 ≤ B) : Family (radix B) B :=
  ⟨basic _,fun i => (Nat.cast_le.mpr (power_bound i)).trans (ceiling_bound hb)⟩

lemma choose_moduli (hb : 1000 ≤ B) : Fourier.Moduli B (list B) := by
  have hu : 100 ≤ B := by linarith only [hb]
  refine ⟨fun _ => listed_pos (basic _),?_,?_⟩
  · intro d hd hh
    exact mem_union_right _ (mem_Icc.mpr ⟨hd,hh⟩)
  intro d hd
  obtain ⟨t,ht,he⟩ := period_range hu hd
  exact (Nat.cast_le.mpr (Nat.le_of_dvd ((basic _).period_pos t) he)).trans
    (period_room hb t ht)

lemma choose_gain (hb : 100 ≤ B) (hm : m = 32) (hs : (S.step:ℝ) ≤ exp B) (n : ℕ) :
    ∃ t : Finset (Index B), t.card ≤ allowance B ∧ ∀ i, i ∉ t →
      Contracts (sites n (radix B) i) (paths n m (radix B) i) (row S.step (radix B i))
        ((B^16)⁻¹) := by
  refine ⟨_,few hb S.positive hs (ceiling B),?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := good_prime S.positive hi
  exact contracts (prime i) (r:=Nat.log i.val (ceiling B)) rfl h2 hb h1 n hm

theorem realize (hb : 100 ≤ B) (hm : m = 32) (hs : (S.step:ℝ) ≤ exp B)
    (hx : Precision (sites n (radix B)) (uniform V.box.sites) (observation (radix B)) B 2)
    (hy : Precision (paths n m (radix B)) (uniform (choices m U ×ˢ V.box.sites))
      (fun A i => reduce (radix B i) A) B 2)
    (hf : Identifies (radix B) B U S V (list B)) :
    Realized (radix B) B U S V (list B) :=
  ⟨choose_family hb,hx,hy,fun i => channel n m S.step ((basic _).pos i),
    choose_gain hb hm hs n,hf⟩


end DF.Residues
end FourTerm
