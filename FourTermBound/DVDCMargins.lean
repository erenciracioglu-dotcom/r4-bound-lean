module

public import FourTermBound.DVParameterSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

def root0 (J : Box) : Pt J.n := fun i => (J.H i / 4 : ℕ)
def step0 (J : Box) : Pt J.n := fun i => (J.H i / 10 : ℕ)

def Within (J : Box) (x : Pt J.n) := ∀ i, 0 ≤ x i ∧ x i ≤ ↑(J.H i / 32)

variable {x y d e : Pt J.n}

lemma nonconstant (hj : Sides J N) (hl : ∀ i, 100 ≤ J.H i)
    (hd : Within J d) (he : Within J e) : d-e+step0 J ≠ 0 := by
  let i : Fin J.n := ⟨0,by rw [hj.dim]; decide⟩
  intro hz
  have ht := congrFun hz i
  simp only [Pi.add_apply,Pi.sub_apply,step0,Pi.zero_apply] at ht
  have hd' := hd i
  have he' := he i
  have hl' := hl i
  omega

lemma within_box (hx : Within J x) (hy : Within J y) (hd : Within J d) (he : Within J e)
    {a : ℕ} (ha : a < 4) : x-y+root0 J + a • (d-e+step0 J) ∈ J.sites := by
  rw [Box.mem]
  intro i
  have hx' := hx i
  have hy' := hy i
  have hd' := hd i
  have he' := he i
  have hp := J.pos i
  change 0 ≤ x i - y i + root0 J i + a • (d i - e i + step0 J i) ∧
    x i - y i + root0 J i + a • (d i - e i + step0 J i) < J.H i
  simp only [nsmul_eq_mul,root0,step0]
  have hh : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hh with rfl|rfl|rfl|rfl <;> norm_num <;> omega

end DC
end FourTerm
