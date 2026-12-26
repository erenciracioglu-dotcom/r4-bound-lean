module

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


variable {I J : Box} {N : ℕ} {W : Progressions I.n} {T : Progressions J.n}
  {A : Fin I.n → ℕ} {f e : Pt I.n → ℝ}

theorem Realized.restricted (h : Realized L (scalarCost b) A T W M)
    (hb : 100 ≤ b) (hv : Physical I b W) (hs : Control I b c l f e)
    (hc : Link.Budget (scalarCost b) c l) :
    Translate.Restricted A T W M (fun x => f x-(1+c)*l*e x) (scalarCost b) := by
  intro φ hφ
  obtain ⟨t,ht,hh⟩ := h.gain
  have hf : (sampler L (scalarCost b) A T W).Free (scalarCost b) t :=
    fun i hi => hh i (mem_sdiff.mp hi).2
  rw [h.signed]
  apply (h.chart.compare hb hv hs (fun x _ => hφ _ _) hc
    (subset_univ t) ht hf).trans
  exact exp_monotone (by linarith only [h.site.large])

/-- The remaining inputs from the residues for DF. These laws and
identities are independent of any test, density or signed margin. -/
def Arithmetic (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (A : Fin I.n → ℕ) (T : Progressions J.n) (b : ℝ),
    (D:ℝ) ≤ b → Ranges I J N A b → b^5000000 ≤ log N →
    Settings I J N A T (scalarCost b) →
      ∃ (R : Finset ℕ) (L : R → ℕ) (M : Finset ℕ), Fourier.Moduli (scalarCost b) M ∧
        ∀ W : Progressions I.n, Physical I b W → Realized L (scalarCost b) A T W M

lemma margin (hD : 0 < (D:ℝ)) (h : 96*((D:ℝ)^2)⁻¹ ≤ c)
    (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b) : 96*(scalarCost b^2)⁻¹ ≤ c :=
  le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hD)
    (pow_le_pow_left₀ hD.le (hd.trans (cost_grows hb)) 2)) (by norm_num)) h

theorem Arithmetic.local_input (h : Arithmetic D) (hD : 0 < (D:ℝ))
    (hh : 96*((D:ℝ)^2)⁻¹ ≤ c) (hc : c ≤ 1) : LocalInput D c := by
  intro I J N A T b hd hr hl hs f item G l _ _ hu hu' _ ht P hP
  obtain ⟨R,L,M,hm,hM⟩ := h I J N A T b hd hr hl hs
  exact ⟨M,hm,fun X => (hM _ (hP X)).restricted hr.large (hP X) ht
    ⟨margin hD hh hr.large hd,hc,hu,hu'⟩⟩


end DF.Residues
end FourTerm
