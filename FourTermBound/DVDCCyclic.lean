module

public import FourTermBound.DVDCSupport
public import FourTermBound.DVDGCyclic
public import FourTermBound.DVParameterSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

instance side_ne (J : Box) (i : Fin J.n) : NeZero (J.H i) := ⟨(J.pos i).ne'⟩

abbrev Residue (J : Box) := (i : Fin J.n) → ZMod (J.H i)

def project (J : Box) : Pt J.n →+ Residue J where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def read (J : Box) (x : Residue J) : Pt J.n := fun i => (x i).val

lemma read_mem (x : Residue J) : read J x ∈ J.sites :=
  (J.mem _).mpr fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (ZMod.val_lt (x i))⟩

lemma read_project {x : Pt J.n} (h : x ∈ J.sites) : read J (project J x) = x := by
  funext i
  have he := (J.mem _).mp h i
  change (↑(x i : ZMod (J.H i)).val : ℤ) = x i
  have ht : (x i).toNat < J.H i := by omega
  rw [← Int.toNat_of_nonneg he.1,Int.cast_natCast,ZMod.val_natCast_of_lt ht]

lemma project_read (x : Residue J) : project J (read J x) = x := by
  funext i
  change (↑((x i).val:ℤ) : ZMod (J.H i)) = x i
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

lemma group_size (J : Box) : Fintype.card (Residue J) = J.sites.card := by
  rw [Fintype.card_pi,J.card]
  exact prod_congr rfl (fun i _ => ZMod.card _)

lemma come_back (J : Box) (f : Pt J.n → ℝ) :
    av (fun x => f (read J x)) = avg J.sites f := by
  have hi : Set.InjOn (read J) (univ : Finset (Residue J)) :=
    fun _ _ _ _ he => (project_read _).symm.trans ((congrArg (project J) he).trans (project_read _))
  have hh : univ.image (read J) = J.sites :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun x _ => read_mem x)
      (by rw [card_image_of_injOn hi,card_univ,group_size])
  rw [av,avg,avg,card_univ,group_size,← sum_image hi,hh]

def frequencies (J : Box) (ξ x : Residue J) := ∏ i, DG.e (ξ i * x i)

lemma basis_value (J : Box) (ξ : Residue J) (i : Fin J.n) :
    frequencies J ξ (fun j => if i = j then 1 else 0) = DG.e (ξ i) := by
  rw [frequencies,prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj,DG.e_zero]
  simp

def dual (J : Box) : DG.Pairing (Residue J) where
  χ := frequencies J
  symm x y := prod_congr rfl (fun _ _ => congrArg DG.e (mul_comm _ _))
  add z x y := by simp only [frequencies,Pi.add_apply,mul_add,DG.e_add,prod_mul_distrib]
  norm z x := by simp [frequencies,norm_prod,DG.e]
  separates x hx := by
    by_contra! h
    apply hx
    funext i
    exact DG.e_one _ ((basis_value J x i).symm.trans (h _))

end DC
end FourTerm
