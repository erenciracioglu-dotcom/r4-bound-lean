module

public import FourTermBound.DVDHAssemble
public import FourTermBound.DVModeRotation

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

open Smoothing
variable {W : Signal.Coordinates F H₀ J.sites b B r t}
  {g : Orbit n d k} {P : DI.Sample.Path n J.n} {K₀ : Vec t →ₗ[ℝ] Signal.Pair d k}
  {z : Vec t}

lemma Shape.constant_values (h : Shape W g P K₀) (hH : 8*B ≤ H)
    (hz : Bounded z 1) {y : Pt J.n} (hy : y ∈ J.sites) :
    let p := F.G.prod (W.e y) ((W.direction y).J z)
    Bounded p.1 (exp H/4) ∧ Bounded p.2 (exp H/4) := by
  apply Phase.growth W.data W.high hH (h.small y hy)
  simpa only [mul_one,Phase.InRange] using W.size y hy _ _ (by norm_num : (0:ℝ) ≤ 1) hz

theorem Shape.constant_outer (h : Shape W g P K₀) (hH : 8*B ≤ H)
    (hz : Bounded z 1) :
    ∃ Q : Exterior (whole J) H d k, ∀ y ∈ J.sites,
      (Signal.projected F H₀).read (W.test.formula y z) =
      (Signal.projected F H₀).read (Q.evaluate F y (pointAt g (site P y))) := by
  obtain ⟨g',hg'⟩ := h.poly
  obtain ⟨E,he⟩ := to_factor (product F.G g' (embed K₀ (Phase.Coordinates.const z)))
  have he' (y) : E.eval (asReal y) = F.G.prod (W.e y) ((W.direction y).J z) := by
    rw [he,hg',h.fixed]
    rfl
  let Q : Exterior (whole J) H d k := {
    left := E
    q := W.q
    u := W.U
    t := W.V
    pos := W.positive
    bound := h.denom.trans (exp_monotone (by linarith only [W.big,W.high,hH]))
    values := by
      intro y hy
      rw [whole_support] at hy
      rw [he']
      exact h.constant_values hH hz hy
    respect := h.residue _ }
  refine ⟨Q,fun y hy => ?_⟩
  have hx := ((W.direction y).split_left (W.e y) (W.right y) (W.commute y hy) z 0).read F
  simp only [add_zero,Signal.Insertion.place,map_zero,Signal.start_zero] at hx
  apply hx.trans
  rw [Exterior.evaluate,← he',← Law.assoc,← h.value]
  rfl

end DH
end FourTerm
