module

public import FourTermBound.DVIndexPath
public import FourTermBound.DVBlockExtension

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {x y a b : ℝ} {S : ℝ → Prop}


variable {N : ℕ} {V : Progressions n} {i : Fin n}


variable {M : ℕ}


def Span (P : Vec n → Prop) (N : ℕ) (x y : Vec n) :=
  ∃ z, ∀ j : ℕ, j ≤ 2*N → P (go x z j) ∧ P (go y z j)

variable {P : Vec n → Prop} {Q : Vec m → Prop}
  {x y : Vec n} {u v : Vec m}

lemma Span.pairing (h : Span P N x y) (k : Span Q N u v) :
    Span (join P Q) N (Fin.append x u) (Fin.append y v) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨Fin.append z w,?_⟩
  intro i hi
  rw [append_go,append_go]
  exact ⟨⟨_,_,(hz i hi).1,(hw i hi).1,rfl⟩,⟨_,_,(hz i hi).2,(hw i hi).2,rfl⟩⟩

lemma axis_product {z : Vec n} (h : ∀ i, onAxis V i (z i)) :
    onProduct V z := by
  choose t ht he using h
  exact ⟨_,(V.mem_support t).mpr ht,funext he⟩

lemma span_discrete {x y : Pt n} (hx : x ∈ V.support) (hy : y ∈ V.support)
    (hn : 1 ≤ (N:ℝ)) (hd : ∀ i, 4*(N:ℝ)*|(x i:ℝ)-y i| ≤ V.len i) :
    Span (onProduct V) N (asReal x) (asReal y) := by
  have hu := (V.mem_support _).mp hx
  have hv := (V.mem_support _).mp hy
  choose z h₁ h₂ using fun i => two_ways (hu i) (hv i) hn (hd i)
  exact ⟨z,fun j hj => ⟨axis_product (fun i => h₁ i j hj),axis_product (fun i => h₂ i j hj)⟩⟩

end DN.Stretch
end FourTerm
