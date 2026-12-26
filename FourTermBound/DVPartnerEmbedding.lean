module

public import FourTermBound.DVPairedSystems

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

namespace Block
variable (e : Fin f ↪ Fin l)

def read {α : Type} (y : Fin l → α) (i : Fin f) := y (e i)

def pad {α : Type} [Zero α] (x : Fin f → α) : Fin l → α := Function.extend e x 0

lemma pad_at {α : Type} [Zero α] (x : Fin f → α) (i : Fin f) : pad e x (e i) = x i :=
  e.injective.extend_apply x 0 i

lemma pad_off {α : Type} [Zero α] (x : Fin f → α) (i : Fin l) (h : ¬∃ j, e j = i) :
    pad e x i = 0 := Function.extend_apply' (f:=e) x (0 : Fin l → α) i h

lemma pad_sum {α : Type} [Zero α] (x : Fin f → α) (u : Fin l → α → ℝ)
    (hu : ∀ j, u j 0 = 0) : ∑ j, u j (pad e x j) = ∑ i, u (e i) (x i) := by
  have he : ∑ j ∈ univ.image e, u j (pad e x j) = ∑ j, u j (pad e x j) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [pad_off _ _ _ (by simpa using hi),hu]
  rw [← he,sum_image e.injective.injOn]
  simp only [pad_at]

lemma row (x : Pt f) (y : Vec l) : rowValue (pad e x) y = rowValue x (read e y) :=
  pad_sum e x (fun j a => (a:ℝ)*y j) (by simp)

lemma small {x : Pt f} (hx : smallRow x (exp L)) : smallRow (pad e x) (exp L) := by
  intro i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    rw [pad_at]
    exact hx j
  rw [pad_off _ _ _ h,Int.cast_zero,abs_zero]
  exact (exp_pos _).le

def project (x : Twin d l) : Twin d f := (x.1,read e x.2)
def liftRows (R : System d f) : System d l := R.image fun p => (p.1,pad e p.2)

lemma low (h : lowRows R L) : lowRows (liftRows e R) L := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  exact ⟨(h r hr).1,small e (h r hr).2⟩

lemma kernel (R : System d f) (x : Twin d l) :
    vanishes (liftRows e R) x ↔ vanishes R (project e x) := by
  simp only [vanishes,liftRows,forall_mem_image,row,project]

end Block

end DH
end FourTerm
