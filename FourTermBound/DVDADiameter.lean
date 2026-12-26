module

public import FourTermBound.DVDADetect
public import FourTermBound.DVDACut
public import FourTermBound.DVDAFlags

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {U S : Finset (G × G)} {k : ℕ}

def Small (C : Pairing G) (u : G) (A : Finset (G × G)) (r : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, ‖C.χ x.2 u - C.χ y.2 u‖ ≤ r

omit [Fintype G] in
lemma Small.twice {u : G} (h : Small C u A r) : Small C u (A+A) (r+r) := by
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp hy
  rw [Prod.snd_add,Prod.snd_add,C.symm _ u,C.symm (c.2+d.2) u,C.add,C.add,
    C.symm u a.2,C.symm u b.2,C.symm u c.2,C.symm u d.2]
  rw [show C.χ a.2 u*C.χ b.2 u-C.χ c.2 u*C.χ d.2 u =
    (C.χ a.2 u-C.χ c.2 u)*C.χ b.2 u+C.χ c.2 u*(C.χ b.2 u-C.χ d.2 u) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,C.norm,C.norm,mul_one,one_mul]
  exact add_le_add (h a ha c hc) (h b hb d hd)

omit [Fintype G] in
lemma Small.fourth {u : G} (h : Small C u A (1/16)) :
    Small C u (4 • A) (1/4) := by
  rw [four,Derivatives.twice,show (1/4:ℝ) = 1/16+1/16+(1/16+1/16) by norm_num]
  exact h.twice.twice

omit [Fintype G] in
lemma narrowed {u : G} (h : Small C u U (1/16)) (hs : U ⊆ A) :
    vertical U ⊆ quiet C (vertical A) u := by
  intro z hz
  apply mem_filter.mpr
  refine ⟨mono_vert hs hz,?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp (mem_filter.mp hz).1
  have he : C.χ (x-y).2 u * C.χ y.2 u = C.χ x.2 u := by
    rw [Prod.snd_sub,C.symm _ u,C.symm y.2 u,← C.add,sub_add_cancel,C.symm]
  rw [← mul_one ‖_ - (1:ℂ)‖,← C.norm y.2 u,← norm_mul,sub_mul,one_mul,he,C.norm]
  exact (h.fourth x hx y hy).trans (by norm_num)

end DG.Derivatives
end FourTerm
