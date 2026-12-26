module

public import FourTermBound.DVDGCharacters
public import FourTermBound.DVDGTruncate
public import FourTermBound.DVDGLinear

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

variable {ξ ζ : Padded I}

variable {f : Pt I.n → ℂ} {P : DI.Sample.Path I.n J.n} {a : Pt J.n} {ε : ℝ}

open Pairing

def extension (I : Box) (f : Pt I.n → ℂ) (y : Padded I) :=
  if h : ∃ x ∈ I.sites, pad I x = y then f h.choose else 0

lemma cap (hf : BoundedInput I f) (y : Padded I) : ‖extension I f y‖ ≤ 1 := by
  unfold extension
  split
  · exact hf.1 _
  simp

lemma power_cap (hf : BoundedInput I f) : power (extension I f) ≤ 1 :=
  avg.bound univ_nonempty fun y _ => pow_le_one₀ (norm_nonneg _) (cap hf y)

lemma local_apply (hf : BoundedInput I f) (hx : ∀ i, |x i| ≤ 2*(I.H i:ℤ)) :
    extension I f (pad I x) = f x := by
  unfold extension
  split
  next h =>
    apply congrArg f
    ext i
    apply pad_unique (m:=I.H i) (congrFun h.choose_spec.2 i)
    have hh := (I.mem _).mp h.choose_spec.1 i
    have hl := abs_le.mp (hx i)
    omega
  next hn =>
    exact (hf.2 x (fun he => hn ⟨x,he,rfl⟩)).symm

lemma path_bound (hr : Ranges I J N U b) (hP : P ∈ (rule I J.n U).nodes)
    (ha : a ∈ J.sites) (i : Fin I.n) :
    |site P a i| ≤ 2*(I.H i:ℤ) := by
  have hm (j : Fin J.n) : |a j * P.1 i j| ≤ (N:ℤ)*U i := by
    rw [abs_mul]
    have he := (J.mem _).mp ha j
    have hs : |a j| ≤ N := by
      rw [abs_of_nonneg he.1]
      exact he.2.le.trans (by exact_mod_cast hr.sides j)
    exact mul_le_mul hs (in_band.mp (directions.mp (DI.Sample.supported.mp hP).1 _ _))
      (abs_nonneg _) (by positivity)
  have ht : |motion P.1 a i| ≤ I.H i := by
    change |∑ j, a j * P.1 i j| ≤ _
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=univ) (fun j _ => hm j)).trans
    rw [sum_const,card_univ,Fintype.card_fin,hr.dim,nsmul_eq_mul]
    have hu : 3200*(N:ℤ)*U i ≤ I.H i := by exact_mod_cast hr.upper i
    norm_num
    linarith only [hu,show (0:ℤ) ≤ N*U i by positivity]
  have hh := (I.mem _).mp (DI.Sample.supported.mp hP).2 i
  rw [site,Pi.add_apply]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hh.1]
  linarith only [hh.2,ht]

lemma agrees (hr : Ranges I J N U b) (hf : BoundedInput I f)
    (hP : P ∈ (rule I J.n U).nodes) (ha : a ∈ J.sites) :
    extension I f (pad I (site P a)) = f (site P a) :=
  local_apply hf (path_bound hr hP ha)

end DG
end FourTerm
