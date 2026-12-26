module

public import FourTermBound.DVDGPadded

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}

variable {α β : Type} {u' : Finset α} {t : Finset β}

lemma cavg_prod (u : Finset α) (t : Finset β) (f : α × β → ℂ) :
    cavg (u ×ˢ t) f = cavg u (fun x => cavg t (fun z => f (x,z))) := by
  rw [cavg,sum_product,card_product,Nat.cast_mul,Complex.ofReal_mul]
  simp only [cavg,div_eq_mul_inv,← sum_mul,mul_inv]
  ring

lemma cavg_resample (ht : t.Nonempty) (put : α → β → α) (get : α → β)
    (hp : ∀ x ∈ u', ∀ z ∈ t, put x z ∈ u')
    (hg : ∀ x ∈ u', get x ∈ t)
    (hi : ∀ x z, put (put x z) (get x) = x)
    (hr : ∀ x z, get (put x z) = z) (f : α → ℂ) :
    cavg u' f = cavg u' (fun x => cavg t (fun z => f (put x z))) := by
  let F := fun y : α × β => (put y.1 y.2,get y.1)
  have hm (y : α × β) (hy : y ∈ u' ×ˢ t) : F y ∈ u' ×ˢ t := by
    obtain ⟨hx,hz⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨hp _ hx _ hz,hg _ hx⟩
  have he (y : α × β) : F (F y) = y := by simp only [F,hi,hr]
  have hh : cavg (u' ×ˢ t) (fun y => f y.1) = cavg (u' ×ˢ t) (fun y => f (F y).1) := by
    unfold cavg
    congr 1
    exact sum_bij' (fun y _ => F y) (fun y _ => F y) hm hm (fun y _ => he y)
      (fun y _ => he y) (fun y _ => by rw [he])
  simp only [cavg_prod,cavg.const ht,F] at hh
  exact hh

lemma avg_resample (ht : t.Nonempty) (put : α → β → α) (get : α → β)
    (hp : ∀ x ∈ u', ∀ z ∈ t, put x z ∈ u')
    (hg : ∀ x ∈ u', get x ∈ t)
    (hi : ∀ x z, put (put x z) (get x) = x)
    (hr : ∀ x z, get (put x z) = z) (f : α → ℝ) :
    avg u' f = avg u' (fun x => avg t (fun z => f (put x z))) := by
  apply Complex.ofReal_injective
  simpa only [cavg.cast] using cavg_resample ht put get hp hg hi hr (fun y => (f y:ℂ))

structure Axes (m : ℕ) where
  i : Fin m
  j : Fin m
  ne : i ≠ j

namespace Axes
variable (A B : Axes m) (V : Progressions m)
def get (x : Pt m) : Pair := (x A.i,x A.j)
def put (x : Pt m) (z : Pair) : Pt m :=
  fun j => if j = A.i then z.1 else if j = A.j then z.2 else x j

lemma back (x : Pt m) (z : Pair) : A.put (A.put x z) (A.get x) = x := by
  ext j
  by_cases hi : j = A.i
  · simp [hi,put,get]
  by_cases hj : j = A.j <;> simp [hj,hi,put,get,A.ne.symm]

lemma read (x : Pt m) (z : Pair) : A.get (A.put x z) = z := by
  simp [get,put,A.ne.symm]

end Axes

end DG
end FourTerm
