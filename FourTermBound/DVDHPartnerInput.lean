module

public import FourTermBound.DVDHPartners
public import FourTermBound.DVDHMatches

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

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b B (exp (-b)) t}
  {S : DK.Frame t} {o : Phase.Code n t}

lemma choice_cost (hh : Limits b B L H r t J.n) (hΦ : (Φ.card:ℝ) ≤ exp L) :
    ((Phase.book Φ (Signal.band (12*B) t)).card:ℝ)*exp (-r) < exp (-L) := by
  have hr := (Signal.band_size (show 100 ≤ 12*B by linarith only [hh.high]) t).trans
    (exp_monotone hh.modes)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Phase.count_book hh.large hr hΦ)
    (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [hh.charge]

theorem fixed_partner (hh : Limits b B L H r t J.n)
    (hΦ : (Φ.card:ℝ) ≤ exp L) (R : Rule (DI.Sample.Path n J.n))
    (hs : exp (-L) ≤ R.prob (supported J b B L A w g K₀ Φ)) :
    ∃ g' : Orbit n A.d A.k, exp (-r) ≤ R.prob (related A (whole J) b H w g') := by
  obtain ⟨o,_,ho⟩ := Rule.pigeonhole
    (fun o => related A (whole J) b H w (selected A g K₀ o))
    (fun _ _ h => supported.one hh h) ((choice_cost hh hΦ).trans_le hs)
  exact ⟨_,ho.le⟩

/-- Initial (top-degree) factorization on unrestricted samples, plus
a finite list of linear partners for the significant inserted rows. -/
def PartnerInput (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
      exp (-b) ≤ (rule I J.n U).prob (observed J w b A) →
      ∃ (t : ℕ) (g : Orbit I.n A.d A.k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k)
        (Φ : Finset (Vec I.n)), (t:ℝ) ≤ 2*b ∧ (Φ.card:ℝ) ≤ exp (rowCost b) ∧
        exp (-(rowCost b)) ≤ (rule I J.n U).prob
          (supported J b (firstCost b) (rowCost b) A w g K₀ Φ)

theorem PartnerInput.matching (h : PartnerInput D) : Matching D := by
  intro I J N U b hi hd hr w A hw hf hp
  obtain ⟨t,g,K₀,Φ,ht,hΦ,hs⟩ := h I J N U b hi hd hr w A hw hf hp
  exact fixed_partner (enough hr.large ht hr.dim) hΦ _ hs

theorem PartnerInput.exchange (h : PartnerInput D) : Exchange D :=
  h.matching.exchange

end DH
end FourTerm
