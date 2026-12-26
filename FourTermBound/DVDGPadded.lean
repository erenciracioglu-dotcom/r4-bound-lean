module

public import FourTermBound.DVPairCost
public import FourTermBound.DVPairException
public import FourTermBound.DVDGDensity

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

instance pad_ne (I : Box) (i : Fin I.n) : NeZero (4 * I.H i) :=
  ⟨(Nat.mul_pos (by decide) (I.pos i)).ne'⟩

abbrev Padded (I : Box) := (i : Fin I.n) → ZMod (4*I.H i)

def pad (I : Box) : Pt I.n →+ Padded I where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' := by intros; ext i; simp

lemma pad_apply (I : Box) (x : Pt I.n) (i : Fin I.n) : pad I x i = (x i : ZMod (4*I.H i)) := rfl

lemma padded_card (I : Box) : Fintype.card (Padded I) = ∏ i, 4 * I.H i := by
  rw [Fintype.card_pi]
  exact prod_congr rfl (fun i _ => ZMod.card _)

lemma pad_unique {a b : ℤ} {m : ℕ} (h : (a : ZMod (4*m)) = (b : ZMod (4*m)))
    (h' : (a-b).natAbs < 4*m) : a = b := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_eq_intCast_iff b a _).mp h.symm).dvd
  exact (Int.natAbs_natCast _).symm ▸ h'

lemma pad_inj (hx : x ∈ I.sites) (hy : x' ∈ I.sites) (he : pad I x = pad I x') : x = x' := by
  ext i
  apply pad_unique (m:=I.H i) (congrFun he i)
  have h := (I.mem _).mp hx i
  have h' := (I.mem _).mp hy i
  omega

def columns (U : Fin n → ℕ) := Fintype.piFinset fun i => square (U i)
abbrev Block (n : ℕ) := Fin n → Pair

lemma column_pos (U : Fin n → ℕ) : (columns U).Nonempty := by
  exact ⟨0,Fintype.mem_piFinset.mpr (fun i => mem_product.mpr
    ⟨band_abs.mpr (Nat.zero_le _),band_abs.mpr (Nat.zero_le _)⟩)⟩

def displacement (D : ℕ) (V : Block n) (z : Pair) : Pt n := fun i => D * value z (V i)
def shift (I : Box) (D : ℕ) (V : Block I.n) (z : Pair) := pad I (displacement D V z)

lemma shift_delta (I : Box) (D : ℕ) (V : Block I.n) (z y : Pair) :
    shift I D V z - shift I D V y = shift I D V (z-y) := by
  rw [shift,shift,shift,← map_sub]
  apply congrArg (pad I)
  ext
  simp only [displacement,Pi.sub_apply,value,Prod.fst_sub,Prod.snd_sub]
  ring

end DG
end FourTerm
