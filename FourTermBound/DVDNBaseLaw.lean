module

public import FourTermBound.DVDNRange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

abbrev Inputs (A : Chart p w U) := Seed A × Seed A

namespace Chart
variable (A : Chart p w U)

def prior (call : Call p C δ w t I f U) : Rule (Inputs A) :=
  (Rule.uniform (A.seeds true) (A.seeds_pos call true)).prod
    (Rule.uniform (A.seeds false) (A.seeds_pos call false))

lemma prior_apply (call : Call p C δ w t I f U) (g : Inputs A → ℝ) :
    (A.prior call).apply g = avg (A.seeds true) fun x => avg (A.seeds false) fun y => g (x,y) := by
  rw [prior,Rule.prod_apply _ _ (fun x y => g (x,y))]
  simp only [Rule.uniform_apply]

lemma full (call : Call p C δ w t I f U) : (A.prior call).apply (fun _ => 1) = 1 := by
  rw [A.prior_apply call]
  simp only [avg.const (A.seeds_pos call false),avg.const (A.seeds_pos call true)]

lemma supported (call : Call p C δ w t I f U) (u : Inputs A) :
    u ∈ (A.prior call).nodes ↔ A.supports true u.1 ∧ A.supports false u.2 :=
  mem_product.trans (and_congr (A.mem_seeds _ _) (A.mem_seeds _ _))

def place (u : Inputs A) (z : Pt A.total) (i : Fin I.n) :=
  u.1 i none + u.2 i none + ∑ j, (u.1 i (some j)+u.2 i (some j))*z j

def injective (u : Inputs A) := Set.InjOn (A.place u) (A.box.sites : Set (Pt A.total))

end Chart

def Spatial.inputs (R : Spatial A) : Inputs A := (R.X,R.Y)

lemma Spatial.original (R : Spatial A) : A.place R.inputs = R.site := rfl

lemma Spatial.supported (R : Spatial A) (call : Call p C δ w t I f U) :
    R.inputs ∈ (A.prior call).nodes := (A.supported call _).mpr ⟨R.hx,R.hy⟩

end DN
end FourTerm
