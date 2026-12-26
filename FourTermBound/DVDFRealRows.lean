module

public import FourTermBound.DVDFZTransfer
public import FourTermBound.DVDFRealized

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


lemma roads_present (n m : ℕ) (hq : 0 < q) : (roads n m q).Nonempty :=
  ⟨_,reduce_mem hq (0,0)⟩

lemma row_mass (D q : ℕ) (A : DI.Sample.Path n m) (f : Pt n → ℝ) :
    Tensor.mass (row D q A) f = avg (cube m q) (fun t => f (draw D q A t)) := by
  rw [row,push_mass,unif]

theorem channel (n m D : ℕ) (hq : 0 < q) :
    Channel (uniform (cube n q)) (uniform (roads n m q)) (row D q) := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨full (cube_nonempty _ hq),full (roads_present _ _ hq),
    fun A _ => (full (cube_nonempty m hq)).push (draw D q A),?_,?_⟩
  · intro A _ x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact rems_mem hq _
  intro f
  simp only [unif,row_mass]
  exact mean_z D m q f

theorem contracts {p : ℕ} (hp : Nat.Prime p) (he : q = p^r) (hc : D.Coprime q)
    (hb : 100 ≤ B) (hB : B ≤ p) (n : ℕ) (hm : m = 32) :
    Contracts (uniform (cube n q)) (uniform (roads n m q)) (row D q) ((B^16)⁻¹) := by
  subst m
  have : NeZero q := ⟨he.symm ▸ pow_ne_zero _ hp.ne_zero⟩
  intro f hf
  simp only [unif,row_mass] at hf ⊢
  exact contraction_z hp he hc hb hB f hf


end DF.Residues
end FourTerm
