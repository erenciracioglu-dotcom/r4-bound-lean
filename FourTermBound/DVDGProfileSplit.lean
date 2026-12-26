module

public import FourTermBound.DVDGMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DD DH
open scoped ComplexConjugate
namespace DG.Profile
variable {n d k : ℕ} {b L r : ℝ} {G : Law d 1} {F : Test d k} {T : Vec d → ℂ}
  {a x y : Vec d} {u : Pt k} {g : Orbit n d k}

open DN.Menu DQ
variable {α : Type} {A : α → α → ℂ} {M : ℝ}

theorem separate (ht : DJ.Mode F b u T) (hg : LowLaw G L) (hw : Covariant G T)
    (hb : b ≤ L) (hl : 100 ≤ L) (ha : Bounded a 1) (hm : d*(101*L) ≤ M)
    (X Y : α → Vec d) (p q : α → ℝ)
    (he : ∀ z y, A z y = kernel G T a (X z + Y y) * wave (p z + q y)) :
    Separable A (exp M) (exp (-L)) := by
  choose f hf hh using fun z => mesh ht hg hw hb hl ha (X z)
  refine ⟨Pt d,DQ.cube d (pieces L),
    fun i z => if f z = i then wave (p z) else 0,
    fun i y => kernel G T a (point L i+Y y) * wave (q y),
    (count hl d).trans (exp_monotone hm),?_,?_,?_⟩
  · intro i _ z
    by_cases h : f z = i <;> simp [h,wave.norm]
  · intro i _ y
    rw [norm_mul,wave.norm,mul_one]
    exact cap ht.cap _ _ _
  intro z y
  simp only [ite_mul,zero_mul,sum_ite_eq,hf z,ite_true,he,wave.add]
  rw [mul_left_comm (wave (p z)),← sub_mul,norm_mul,norm_mul,
    wave.norm,wave.norm,one_mul,mul_one]
  exact hh z (Y y)

end DG.Profile
end FourTerm
