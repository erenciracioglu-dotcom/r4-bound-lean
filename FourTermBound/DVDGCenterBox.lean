module

public import FourTermBound.DVDGModel
public import FourTermBound.DVQuadraticSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}


variable {W H : Padded I → ℝ} {Q : QuadSeries I.n}
attribute [local irreducible] npowRec

def unpad (I : Box) (x : Padded I) : Pt I.n :=
  fun i => ((x i).val + 2*(I.H i:ℤ)) % (4*(I.H i:ℤ)) - 2*(I.H i:ℤ)

lemma centered {x : Pt I.n} (hx : ∀ i, |x i| < 2*(I.H i:ℤ)) :
    unpad I (pad I x) = x := by
  ext i
  have he : (((pad I x i).val:ℤ) + 2*(I.H i:ℤ)) % (4*(I.H i:ℤ)) =
      (x i + 2*(I.H i:ℤ)) % (4*(I.H i:ℤ)) := by
    have hh := (ZMod.intCast_eq_intCast_iff' (((pad I x i).val:ℤ) + 2*I.H i)
      (x i + 2*I.H i) (4*I.H i)).mp (by
        rw [Int.cast_add,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,pad_apply])
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
  have hi := abs_lt.mp (hx i)
  rw [unpad,he,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

open DI.Sample
variable {P' : DI.Sample.Path I.n J.n} {a' : Pt J.n}
lemma path_strict (hr : Ranges I J N U b) (hP : P' ∈ (rule I J.n U).nodes)
    (ha : a' ∈ J.sites) (i : Fin I.n) :
    |site P' a' i| < 2*(I.H i:ℤ) := by
  have hm (j : Fin J.n) : |a' j * P'.1 i j| ≤ (N:ℤ)*U i := by
    rw [abs_mul]
    have he := (J.mem _).mp ha j
    have hs : |a' j| ≤ N := by
      rw [abs_of_nonneg he.1]
      exact he.2.le.trans (by exact_mod_cast hr.sides j)
    exact mul_le_mul hs (in_band.mp (directions.mp (DI.Sample.supported.mp hP).1 _ _))
      (abs_nonneg _) (by positivity)
  have ht : |motion P'.1 a' i| < I.H i := by
    change |∑ j, a' j * P'.1 i j| < _
    apply (abs_sum_le_sum_abs _ _).trans_lt
    apply (sum_le_sum (s:=univ) (fun j _ => hm j)).trans_lt
    rw [sum_const,card_univ,Fintype.card_fin,hr.dim,nsmul_eq_mul]
    have hu : 3200*(N:ℤ)*U i ≤ I.H i := by exact_mod_cast hr.upper i
    norm_num
    linarith only [hu,show (0:ℤ) < I.H i by exact_mod_cast I.pos i,show (0:ℤ) ≤ N*U i by positivity]
  have hh := (I.mem _).mp (DI.Sample.supported.mp hP).2 i
  rw [site,Pi.add_apply]
  apply (abs_add_le _ _).trans_lt
  rw [abs_of_nonneg hh.1]
  linarith only [hh.2,ht]


end DG
end FourTerm
