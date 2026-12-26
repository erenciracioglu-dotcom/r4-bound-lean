module

public import FourTermBound.DVStackedRows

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


namespace Stacked
variable {D₀ : Finset (Pt d)} {S : Frame d} {X : Line J.n d}


def cost (d : ℕ) (L : ℝ) := (7*(d:ℝ)+4)*L

theorem join (hL : 0 ≤ L) (hd : (d:ℝ) ≤ L) (hb : ∀ u ∈ D₀, smallRow u (exp L))
    (h : Separate J L D₀ X) (hc : cost d L ≤ B) : Joint J B D₀ X := by
  obtain ⟨S,hS⟩ := Signal.Selection.select D₀
  have hs := hS.uses.height hL hb
  have ht (i : Fin d) : ∃ E R : Line J.n d, Slow J L E ∧ RationalAt L R ∧
      (i ∉ S.free → ∀ y, rowValue (S.M i) (X y-E y-R y) = 0) := by
    by_cases hi : i ∈ S.free
    · exact ⟨0,0,zero_slow,zero_rat hL,fun h' => (h' hi).elim⟩
    obtain ⟨E,R,he,hr,ha⟩ := h _ (hS.uses.2 i hi)
    exact ⟨E,R,he,hr,fun _ => ha⟩
  choose E R he hr ha using ht
  have hn : 0 ≤ (d:ℝ)*L := by positivity
  refine ⟨returnMap S E,returnMap S R,(slow hd hs he).raise ?_,(rational hd hs hr).raise ?_,
    fun y => hS.covers _ (replace S E R ha y)⟩ <;>
    unfold cost at hc <;> unfold Axes.solveCost <;> linarith only [hc,hn,hL]

end Stacked

end DH
end FourTerm
