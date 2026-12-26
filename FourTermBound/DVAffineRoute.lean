module

public import FourTermBound.DVModEmpty
public import FourTermBound.DVEvents

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

abbrev Slopes (n m : ℕ) := Fin n → Pt m
abbrev Path (n m : ℕ) := Slopes n m × Pt n

def band (u : ℕ) : Finset ℤ := Icc (-(u:ℤ)) u

def choices (m : ℕ) (U : Fin n → ℕ) : Finset (Slopes n m) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ => band (U i)

def motion (V : Slopes n m) : Pt m →+ Pt n where
  toFun y i := ∑ j, y j * V i j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]

def site (P : Path n m) (y : Pt m) := P.2 + motion P.1 y

variable {U : Fin n → ℕ} {V W : Slopes n m} {x : Pt n}
  {y z : Pt m} {i : Fin n} {j : Fin m}

lemma in_band {u : ℕ} {x : ℤ} : x ∈ band u ↔ |x| ≤ u := mem_Icc.trans abs_le.symm

lemma band_size (u : ℕ) : (band u).card = 2*u+1 := by
  rw [band,Int.card_Icc]
  omega

lemma directions : V ∈ choices m U ↔ ∀ i j, V i j ∈ band (U i) := by
  simp only [choices,Fintype.mem_piFinset]

lemma stopped (m : ℕ) (U : Fin n → ℕ) : 0 ∈ choices m U := by
  simp [directions,in_band]

def rule (I : Box) (m : ℕ) (U : Fin I.n → ℕ) : Rule (Path I.n m) :=
  Rule.uniform (choices m U ×ˢ I.sites) ⟨(0,0),mem_product.mpr ⟨stopped m U,I.origin⟩⟩

lemma path_avg (I : Box) (m : ℕ) (U : Fin I.n → ℕ) (g : Path I.n m → ℝ) :
    (rule I m U).apply g = avg (choices m U) (fun V => avg I.sites fun x => g (V,x)) := by
  refine (Rule.uniform_apply (choices m U ×ˢ I.sites)
    ⟨(0,0),mem_product.mpr ⟨stopped m U,I.origin⟩⟩ g).trans ?_
  rw [avg,sum_product,card_product,Nat.cast_mul]
  simp only [avg,div_eq_mul_inv,← sum_mul,mul_inv]
  ring

lemma supported {U : Fin I.n → ℕ} {P : Path I.n m} :
    P ∈ (rule I m U).nodes ↔ P.1 ∈ choices m U ∧ P.2 ∈ I.sites :=
  mem_product

lemma sparse {P : Path I.n J.n} (hf : Sparse I f)
    (hi : ∀ y ∈ J.sites, site P y ∈ I.sites) (hj : Set.InjOn (site P) J.sites) :
    Sparse J (f ∘ site P) :=
  Cut.sparse (I:=J) (J:=I) ⟨P.2,motion P.1,hi,hj⟩ hf

end DI.Sample
end FourTerm
