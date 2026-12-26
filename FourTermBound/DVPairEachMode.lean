module

public import FourTermBound.DVOnePairing
public import FourTermBound.DVQuadraticExtract
public import FourTermBound.DVQuadraticRoom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}

namespace QuadSeries
variable {T : QuadSeries n} {E : DJ.Expansion F (b^2)} {g : Orbit J.n d k} {u : Pt k}

lemma cap (g : Orbit J.n d k) (hu : u ∈ E.rows) (y : Pt J.n) :
    ‖DJ.modeValue g u (E.T u) y‖ ≤ 1 := by
  rw [DJ.modeValue,norm_mul,wave.norm,mul_one]
  exact (E.modes u hu).cap _

theorem Covers.matchRow (hb : 100 ≤ b) (h : T.Covers J w F E P (exp (-(b^15))))
    (hs : T.Small (b^289))
    (hu : u ∈ Signal.active E J.sites (w ∘ site P) g.X g.Z (Signal.cutoff b)) :
    ∃ H ∈ T.terms, ∃ v : Pt 1, ∃ V : Vec H.d → ℂ, DJ.Mode H.F (b^289) v V ∧
      smallRow v (exp (10*b^290)) ∧
      exp (-(b^291)) ≤ ‖probeAverage J (DJ.modeValue H.g v V) P (DJ.modeValue g u (E.T u))‖ := by
  obtain ⟨hr,ha⟩ := mem_filter.mp hu
  have hh : Signal.cutoff b ≤ ‖probeAverage J (realInput w) P (DJ.modeValue g u (E.T u))‖ := ha
  obtain ⟨H,hH,he⟩ := h.extract hs hr (exp_pos _).le ((first_room hb).trans_le hh)
  let S := Fejer.central hb (hs.data H hH)
  obtain ⟨v,hv,hv'⟩ := H.obtain_row S (cap g hr) (exp_pos _).le ((second_room hb).trans_le he)
  exact ⟨H,hH,v,S.T v,S.modes v hv,S.height v hv,hv'⟩

lemma Tracks.retain (h : T.Tracks J R w F E (b^16)) (hb : 100 ≤ b)
    {q : DI.Sample.Path n J.n → Prop} (hp : exp (-b) ≤ R.prob q) :
    exp (-(b^1000)) ≤ R.prob (fun P => q P ∧ T.Covers J w F E P (exp (-(b^15)))) := by
  have hh := R.discard q (fun P => ¬ T.Covers J w F E P (exp (-(b^15))))
  simp only [not_not] at hh
  apply le_trans _ hh
  linarith only [hp,h.bad (b^15),tail_room hb]

end QuadSeries

end DG
end FourTerm
