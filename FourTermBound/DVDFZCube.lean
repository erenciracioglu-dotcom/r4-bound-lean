module

public import FourTermBound.DVCubeAvg
public import FourTermBound.DVDFPathContract
public import FourTermBound.DVAffineRoute
public import FourTermBound.DVDFPushLaw
public import Mathlib.Data.ZMod.Basic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DI.Sample Tensor
variable [NeZero q]

lemma transport {ι α : Type} [Fintype ι] [DecidableEq α]
    (f : ι → α) (S : Finset α) (h : Function.Injective f)
    (hf : ∀ i, f i ∈ S) (hc : Fintype.card ι = S.card) (g : α → ℝ) :
    avg S g = avg univ (fun i => g (f i)) := by
  have he : univ.image f = S := eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hf i)
    (by rw [card_image_of_injective _ h,card_univ,hc])
  unfold avg
  rw [← he,card_image_of_injective _ h,sum_image h.injOn]

abbrev Group (n q : ℕ) := Fin n → ZMod q

def read (q : ℕ) (x : Pt n) : Group n q := fun i => x i

def liftZ (v : Group n q) : Pt n := fun i => (v i).val

def liftF (v : Fin n → Fin q) : Pt n := fun i => (v i).val

lemma read_lift (v : Group n q) : read q (liftZ v) = v := by
  ext i
  simp only [read,liftZ,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma lift_mem (v : Group n q) : liftZ v ∈ cube n q :=
  cube_mem.mpr fun i => ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (v i).val_lt⟩

lemma lift_read (x : Pt n) : liftZ (read q x) = rems q x := by
  apply (fixed (lift_mem (read q x))).symm.trans
  ext i
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp (congrFun (read_lift (read q x)) i)

lemma cube_group (g : Pt n → ℝ) :
    avg (cube n q) g = avg univ (fun v : Group n q => g (liftZ v)) := by
  apply transport liftZ _ (Function.LeftInverse.injective (g:=read q) read_lift) lift_mem
  simp only [Group,Fintype.card_fun,ZMod.card,Fintype.card_fin,cube_card]

omit [NeZero q] in
lemma cube_fin (g : Pt n → ℝ) :
    avg (cube n q) g = avg univ (fun v : Fin n → Fin q => g (liftF v)) := by
  apply transport liftF
  · intro a b h
    exact funext fun i => Fin.ext (Int.ofNat_injective (congrFun h i))
  · exact fun a => cube_mem.mpr fun i =>
      ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (a i).isLt⟩
  simp [cube_card]


end DF.Residues
end FourTerm
