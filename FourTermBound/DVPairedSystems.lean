module

public import FourTermBound.DVChangeAllRows
public import FourTermBound.DVProjectionGeometry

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

/-- Fixed data after choosing the significant rows and the partners.
Each retained row may use its own horizontal space. -/
structure Pairs (n d k f : ℕ) where
  S : Frame k
  W : Law f k
  X : Line n f
  Z : Pt n → Vec k
  pure : Pure Z
  R : Fin k → System d f

namespace Pairs
variable (Q : Pairs n d k f)

def allRows := (univ \ Q.S.free).biUnion Q.R

def onSlope (P : DI.Sample.Path n m) := Q.X.comp (motion P.1)

structure Valid (G : Law d k) (L : ℝ) : Prop where
  good : Q.S.good L
  target : LowLaw G L
  partner : LowLaw Q.W L
  rows : ∀ i, i ∉ Q.S.free → lowRows (Q.R i) L
  isotropic : ∀ i, i ∉ Q.S.free → ∀ x y, vanishes (Q.R i) x → vanishes (Q.R i) y →
    joint Q.S G Q.W x y i = 0

def Matched (G : Law d k) (H₀ : AddSubgroup (Vec k)) (J : Box) (L : ℝ)
    (P : DI.Sample.Path n J.n) (g₀ : Orbit J.n d k) :=
  (∀ z, Q.S.space.mem z → z ∈ H₀) ∧
  ∀ i, i ∉ Q.S.free → ∃ V : DivisionPair J d f L,
    V.Fits (Q.R i) (direction g₀) (Q.onSlope P) ∧
    V.Equation Q.S G Q.W i (direction g₀) (Q.onSlope P)
      (fun y => (principal g₀ y).2) (Q.Z ∘ motion P.1) L

lemma mem_all (r) : r ∈ Q.allRows ↔ ∃ i, i ∉ Q.S.free ∧ r ∈ Q.R i := by
  simp [allRows]

lemma restrict {x : Twin d f} (h : vanishes Q.allRows x) {i} (hi : i ∉ Q.S.free) :
    vanishes (Q.R i) x := fun r hr => h r ((Q.mem_all r).mpr ⟨i,hi,hr⟩)

variable {Q}

lemma Valid.height (h : Q.Valid G L) : lowRows Q.allRows L := by
  intro r hr
  obtain ⟨i,hi,hp⟩ := (Q.mem_all r).mp hr
  exact h.rows i hi _ hp

lemma Valid.isotropic_all (h : Q.Valid G L) (x y) (hx : vanishes Q.allRows x)
    (hy : vanishes Q.allRows y) (i) (hi : i ∉ Q.S.free) : joint Q.S G Q.W x y i = 0 :=
  h.isotropic i hi x y (Q.restrict hx hi) (Q.restrict hy hi)

lemma Matched.individual (h : Q.Matched G H₀ J L P g₀) :
    Stacked.Individual J L Q.allRows (direction g₀) (Q.onSlope P) := by
  intro r hr
  obtain ⟨i,hi,hp⟩ := (Q.mem_all r).mp hr
  obtain ⟨V,hv,_⟩ := h.2 i hi
  exact ⟨V.e,V.r,V.E,V.D,V.es,V.rr,V.Es,V.Dr,fun y => hv y r hp⟩

theorem Matched.solve (h : Q.Matched G H₀ J L P g₀) (hv : Q.Valid G L)
    (hl : 0 ≤ L) (hd : ((d+f:ℕ):ℝ) ≤ L+L) (hc : Stacked.cost (d+f) (L+L) ≤ B) :
    ∃ V : DivisionPair J d f B, V.Fits Q.allRows (direction g₀) (Q.onSlope P) := by
  obtain ⟨e,u,E,v,he,hu,hE,hv',ha⟩ :=
    Stacked.simultaneous hl hd hv.height h.individual hc
  exact ⟨⟨e,u,E,v,he,hu,hE,hv'⟩,ha⟩

end Pairs

end DH
end FourTerm
