module

public import FourTermBound.DVDAVertical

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

omit [Fintype G] in
lemma twice (A : Finset (G × G)) : 2 • A = A+A := two_nsmul A

omit [Fintype G] in
lemma four (A : Finset (G × G)) : 4 • A = 2 • A + 2 • A := add_nsmul A 2 2

omit [Fintype G] in
lemma mono_sum (h : U ⊆ A) (k : ℕ) : k • U ⊆ k • A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_add.mpr ⟨y,ih hy,z,h hz,rfl⟩

omit [Fintype G] in
lemma mono_vert (h : U ⊆ A) : vertical U ⊆ vertical A := by
  intro z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp h1
  exact mem_filter.mpr ⟨Finset.mem_sub.mpr ⟨x,mono_sum h 4 hx,y,mono_sum h 4 hy,rfl⟩,h2⟩

omit [Fintype G] in
lemma proper (h : vertical A = ∅) : Set.InjOn Prod.fst {x : G × G | x ∈ (2 • A - 2 • A : Finset (G × G))} := by
  intro x hx y hy he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_sub.mp hy
  apply Prod.ext he
  by_contra hh
  have hm : (a-b)-(c-d) ∈ vertical A := by
    apply mem_filter.mpr
    refine ⟨?_,sub_eq_zero.mpr he,sub_ne_zero.mpr hh⟩
    rw [four]
    exact Finset.mem_sub.mpr ⟨a+d,Finset.mem_add.mpr ⟨_,ha,_,hd,rfl⟩,
      b+c,Finset.mem_add.mpr ⟨_,hb,_,hc,rfl⟩,by abel⟩
  rw [h] at hm
  exact notMem_empty _ hm

end DG.Derivatives
end FourTerm
