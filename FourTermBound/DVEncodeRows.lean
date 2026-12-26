module

public import FourTermBound.DVCompressSystem
public import FourTermBound.DVPairedTransport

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

namespace Pairs
variable {Q : Pairs n d k f}

open Catalogue
variable {R₁ : Fin k → System d f}

def encoded (Q : Pairs n d k f) (C : Fin k → Code d f) :=
  Q.replaceRows (fun i => unpack (C i))

lemma Valid.encode (h : (Q.replaceRows R₁).Valid G L) :
    ∃ C ∈ book d f k L, (Q.encoded C).Valid G L ∧
      ∀ i, i ∉ Q.S.free → ∀ x, vanishes (R₁ i) x → vanishes (unpack (C i)) x := by
  have hh (i : Fin k) : ∃ T ∈ single d f L, i ∉ Q.S.free → Represents (R₁ i) T L := by
    by_cases hi : i ∈ Q.S.free
    · obtain ⟨T,ht⟩ := represent (d:=d) (f:=f) (L:=L) (R:=∅) (by simp [lowRows])
      exact ⟨T,ht.listed,fun hi' => (hi' hi).elim⟩
    obtain ⟨T,ht⟩ := represent (R:=R₁ i) (h.rows i hi)
    exact ⟨T,ht.listed,fun _ => ht⟩
  choose C hc he using hh
  refine ⟨C,tuples_mem.mpr hc,⟨h.good,h.target,h.partner,fun i hi => (he i hi).size,?_⟩,
    fun i hi x => ((he i hi).same x).mpr⟩
  intro i hi x y hx hy
  exact h.isotropic i hi x y (((he i hi).same x).mp hx) (((he i hi).same y).mp hy)

variable {Q : Pairs n A.d A.k f}

/-- Each sample may supply different spaces cut out by integral rows. -/
def flexible (J : Box) (b L : ℝ) (A : DI.Item) (w : Pt n → ℝ)
    (Q : Pairs n A.d A.k f) (P : DI.Sample.Path n J.n) :=
  ∃ R, (Q.replaceRows R).Valid A.F.G L ∧ paired J b L A w (Q.replaceRows R) P

def admissible (Q : Pairs n d k f) (G : Law d k) (L : ℝ) :=
  (book d f k L).filter (fun C => (Q.encoded C).Valid G L)

lemma flexible.encode (h : flexible J b L A w Q P) :
    ∃ C ∈ Q.admissible A.F.G L, paired J b L A w (Q.encoded C) P := by
  obtain ⟨R,hv,g₀,D,he,hm⟩ := h
  obtain ⟨C,hc,hC,ha⟩ := hv.encode
  exact ⟨C,mem_filter.mpr ⟨hc,hC⟩,g₀,D,he,
    hm.transport le_rfl (R₁:=fun i => unpack (C i)) ha⟩

end Pairs

end DH
end FourTerm
