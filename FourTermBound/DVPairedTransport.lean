module

public import FourTermBound.DVDHPairInput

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

namespace DivisionPair

def raise (V : DivisionPair J d f L) (h : L ≤ B) : DivisionPair J d f B :=
  ⟨V.e,V.r,V.E,V.D,V.es.raise h,V.rr.raise h,V.Es.raise h,V.Dr.raise h⟩

end DivisionPair

namespace Pairs
variable {Q : Pairs n d k f}

def replaceRows (Q : Pairs n d k f) (R : Fin k → System d f) : Pairs n d k f :=
  {Q with R := R}

lemma Valid.increase (h : Q.Valid G L) (hc : L ≤ B) : Q.Valid G B :=
  ⟨fun i j => (h.good i j).trans (exp_monotone hc),h.target.raise hc,h.partner.raise hc,
    fun i hi r hr => ⟨fun j => ((h.rows i hi r hr).1 j).trans (exp_monotone hc),
      fun j => ((h.rows i hi r hr).2 j).trans (exp_monotone hc)⟩,h.isotropic⟩

lemma Matched.transport (h : Q.Matched G H₀ J L P g₀) (hc : L ≤ B)
    {R₁ : Fin k → System d f}
    (he : ∀ i, i ∉ Q.S.free → ∀ x, vanishes (Q.R i) x → vanishes (R₁ i) x) :
    (Q.replaceRows R₁).Matched G H₀ J B P g₀ := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨V,hv,z,t,hs,hr,hz,ht,ha⟩ := h.2 i hi
  exact ⟨V.raise hc,fun y => he i hi _ (hv y),z,t,hs.raise hc,hr.raise hc,hz,ht,ha⟩

lemma paired.increase {Q : Pairs n A.d A.k f} (h : paired J b L A w Q P)
    (hc : L ≤ B) : paired J b B A w Q P := by
  obtain ⟨g₀,D,hg,he⟩ := h
  exact ⟨g₀,D,hg,he.transport hc (R₁:=Q.R) (fun _ _ _ hx => hx)⟩

end Pairs

end DH
end FourTerm
