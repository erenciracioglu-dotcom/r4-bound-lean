module

public import FourTermBound.DVDNRootCap
public import FourTermBound.DVDNOffset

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

namespace Chart
variable (A : Chart p w U)

def alter (X : Seed A) (x : Pt I.n) : Seed A :=
  fun i => Function.update (X i) none (x i)

lemma alter_mem {X : Seed A} {x : Pt I.n} (hX : X ∈ A.seeds true) (hx : x ∈ A.roots) :
    A.alter X x ∈ A.seeds true := by
  have hh := avg.mem_rectangle.mp hX
  apply avg.mem_rectangle.mpr
  intro i j
  cases j with
  | none => simpa [alter] using Fintype.mem_piFinset.mp hx i
  | some j => simpa [alter] using hh i (some j)

theorem redraw_root (call : Call p C δ w t I f U) (g : Inputs A → ℝ) :
    (A.prior call).apply g = (A.prior call).apply fun u =>
      avg A.roots fun x => g (A.resetRoot u x) := by
  rw [A.prior_apply call,A.prior_apply call,avg.commute,avg.commute (A.seeds true) (A.seeds false)]
  apply avg.congr
  intro y _
  symm
  apply avg.redraw (A.roots_pos call) (fun u => (A.alter u.1 u.2,fun i => u.1 i none))
    _ _ (fun X => g (X,y))
  · intro u hu
    obtain ⟨hx,hz⟩ := mem_product.mp hu
    exact mem_product.mpr ⟨A.alter_mem hx hz,
      Fintype.mem_piFinset.mpr (fun i => avg.mem_rectangle.mp hx i none)⟩
  · rintro ⟨X,x⟩
    simp [alter]
    funext i
    simp [alter]

lemma interior_present (R : Spatial A) {z : Pt A.total} (hz : z ∈ A.box.sites)
    {y : Pt I.n} (hy : interior p I y) : y-A.tailSite R.inputs z ∈ A.roots := by
  rw [A.roots_mem]
  intro i
  have he := abs_le.mp (A.tailSite_small R hz i)
  have ht : 0 < tau (B p) := exp_pos _
  rw [Pi.sub_apply,Int.cast_sub,sub_div]
  constructor <;> linarith only [(hy i).1,(hy i).2,he.1,he.2,ht]

lemma reset_support (R : Spatial A) {x : Pt I.n} (hx : x ∈ A.roots)
    {z : Pt A.total} (hz : z ∈ A.box.sites) :
    x + A.tailSite R.inputs z ∈ I.sites := by
  rw [← A.place_reset]
  let S : Spatial A := ⟨A.alter R.X x,R.Y,
    (A.mem_seeds _ _).mp (A.alter_mem ((A.mem_seeds _ _).mpr R.hx) hx),R.hy⟩
  exact S.into hz

end Chart
end DN
end FourTerm
